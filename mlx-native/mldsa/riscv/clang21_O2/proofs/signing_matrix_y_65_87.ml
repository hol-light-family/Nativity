(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform.ml";;

let mldsa_signing_matrix_y rows lanes entry ntt_entry dot_entry inv_entry sites ntt dot_th inv =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n lanes,`lanes:num`;
    n(1024*rows),`outbytes:num`;n(1024*lanes),`inbytes:num`;n(1024*lanes*rows),`matbytes:num`;
    n(256*rows),`outwords:num`;n(256*lanes),`inwords:num`;n(256*lanes*rows),`matwords:num`] in
  let _,copy=mldsa_signing_copy_words (256*lanes) in
  prove
 (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !r a y tmp pc stackpointer ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 4 mc /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 r /\ aligned 4 a /\ aligned 4 tmp /\
      PAIRWISE nonoverlapping [r,outbytes;tmp,inbytes;word_sub stackpointer (word 96),96] /\
      ALLPAIRS nonoverlapping [r,outbytes;tmp,inbytes;word_sub stackpointer (word 96),96]
                              [word pc,libmldsa_size;ea,el;a,matbytes;y,inbytes] ==>
      ?delta. !e A Y ms rb. ensures riscv
        (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
             read PC s = word(pc+entry) /\ read RA s=ra /\ read SP s=stackpointer /\ C_ARGUMENTS [r;a;y;tmp] s /\
             (!i. i<matwords ==> read(memory :> bytes32(word_add a (word(4*i)))) s = A i) /\
             (!i. i<inwords ==> read(memory :> bytes32(word_add y (word(4*i)))) s = Y i) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s=e)
        (\s. read PC s=ra /\
             (!i. i<outwords ==> read(memory :> bytes32(word_add r (word(4*i)))) s =
                mld_polyvec_map mld_poly_invntt_tomont
                  (mld_polyvec_matrix_pointwise_montgomery lanes A (mld_polyvec_map mld_poly_ntt Y)) i) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [r,outbytes;tmp,inbytes;word_sub stackpointer (word 96),96;a,matbytes;y,inbytes;
                                       word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                                      [r,outbytes;tmp,inbytes;word_sub stackpointer (word 96),96])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(r,outbytes);memory :> bytes(tmp,inbytes);memory :> bytes(word_sub stackpointer (word 96),96)])`,
  let exec=MLDSA_SIGNING_EXEC ("sign_matrix_y_"^string_of_int rows) (entry,last sites+4) in
  let imports=[`val(mc:int32)`;`ms:num`;`rb:num`] in
  let call k target label args =
    let site=el k sites and prev=if k=0 then entry-4 else el(k-1) sites in
    let step a=(a-entry)/4+k+1 in
    RV32_IMAGE_STEPS_TAC exec (step(prev+4)--(step site-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n target,`va:num`] `word(pc+va):int32`) (step site) THEN
    MLDSA_SPONGE_CALL_TAC exec label args (step site+1) in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let mat = at `mld_polyvec_matrix_pointwise_montgomery lanes A (mld_polyvec_map mld_poly_ntt Y)` in
  let row j=if j=0 then `A:num->int32` else vsubst[n(256*lanes*j),`off:num`] `\k. (A:num->int32)(off+k)` in
  let off j a = if j=0 then a else vsubst[n j,`off:num`;a,`a:int32`] `word_add a (word off):int32` in
  let dot j=call (j+2) dot_entry "dot" ([`read events s`;off(1024*j) `r:int32`;off(1024*lanes*j) `a:int32`;`tmp:int32`;
    row j;`mld_polyvec_map mld_poly_ntt Y`;`pc:num`;`read SP s`;`read RA s`] @ imports) in
  let cols=map (fun j -> REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPECL [n lanes;`A:num->int32`;`mld_polyvec_map mld_poly_ntt Y`;n j]
      MLD_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_COEFF))) (0--(rows-1)) in
  let stack=WORD_RULE `word_sub (word_add sp (word 96)) (word 96):int32=sp` in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->witness "copy" (MATCH_MP (SPEC_ALL copy) h)) THEN
  witness "ntt" ntt THEN
  witness "inv" inv THEN
  witness "dot" dot_th THEN
  MAP_EVERY X_GEN_TAC [`r:int32`;`a:int32`;`y:int32`;`tmp:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN REWRITE_TAC[stack;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
  MAP_EVERY (fun j ->
    let off=n(256*lanes*j) in
    SUBGOAL_THEN (vsubst[off,`q:num`;n(256*lanes),`inwords:num`;n(256*lanes*rows),`matwords:num`]
      `!k. k<inwords ==> read(memory :> bytes32(word_add (word_add a (word(4*q))) (word(4*k)))) s0 = (A:num->int32)(q+k)`)
      (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THENL
       [REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM LEFT_ADD_DISTRIB] THEN
        ASM_SIMP_TAC[ARITH_RULE(at(vsubst[off,`q:num`] `k<inwords ==> q+k<matwords`))];ALL_TAC]) (0--(rows-1)) THEN
  call 0 (layout "plt_memcpy") "copy"
    [`read events s`;`tmp:int32`;`y:int32`;`Y:num->int32`;`pc:num`;
                           `ms:num`;`rb:num`;`read SP s`;`read RA s`] THEN
  call 1 ntt_entry "ntt" ([`read events s`;`tmp:int32`;`Y:num->int32`;`pc:num`] @ imports @ [`read SP s`;`read RA s`]) THEN
  MAP_EVERY dot (0--(rows-1)) THEN
  SUBGOAL_THEN (vsubst[mk_var("s"^string_of_int((el(rows+1) sites-entry)/4+rows+3),`:riscvstate`),`s:riscvstate`;n rows,`rows:num`;n(256*rows),`outwords:num`;n lanes,`lanes:num`] `!i. i<outwords ==> read(memory :> bytes32(word_add r (word(4*i)))) s =
                                 mld_polyvec_matrix_pointwise_montgomery lanes A (mld_polyvec_map mld_poly_ntt Y) i`) ASSUME_TAC THENL
   [POLYVEC_JOIN_TAC rows THEN ASM_SIMP_TAC(cols @ mldsa_vec_word_offsets rows);ALL_TAC] THEN
  call (rows+2) inv_entry "inv" ([`read events s`;`r:int32`;mat;`pc:num`] @ imports @ [`read SP s`;`read RA s`]) THEN
  let dot_frame=if lanes=5 then 16 else 48 in
  let dot_base=WORD_RULE(vsubst[n dot_frame,`d:num`;n(64-dot_frame),`left:num`]
    `word_sub (word_add sp (word 64)) (word d):int32=word_add sp (word left)`) in
  let norm=WORD_RULE `(word_sub (word_add sp (word 96)) (word 64):int32 = word_add sp (word 32)) /\
                        (word_sub (word_add sp (word 64)) (word 64):int32 = sp)` in
  RULE_ASSUM_TAC(REWRITE_RULE[norm;dot_base]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(32 address_uarch_event)list`))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[norm;dot_base] THEN REPEAT CONJ_TAC THEN FIRST
   [MLDSA_SIGNING_TRACE_TAC;MONOTONE_MAYCHANGE_TAC THEN NO_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
