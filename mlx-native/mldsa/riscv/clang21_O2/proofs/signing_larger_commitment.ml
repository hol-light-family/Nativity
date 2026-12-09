(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_vec_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_caddq_vec_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_hash_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_44_full_spec.ml";;

let mldsa_signing_larger_commitment rows lanes headpc challengepc (matrixpc,caddqpc,packpc)
    (matoff,seedoff,ctxoff,woff,woff1,tmpoff,yoff,ctoff) mureg index mask matrix caddq pack hash =
  let n=mk_small_numeral and start=headpc+48 and ctlen=8*rows in
  let layout=vsubst[n headpc,`headpc:num`;n challengepc,`challengepc:num`;n(start+340),`afterpc:num`;
    n rows,`rows:num`;n lanes,`lanes:num`;n ctlen,`ctlen:num`;n(128*rows),`packed:num`;
    n(256*rows),`wwords:num`;n(256*lanes),`ywords:num`;n(256*rows*lanes),`matwords:num`;
    n(1024*rows*lanes),`matbytes:num`;n(ctoff+ctlen-ctxoff),`span:num`;
    n matoff,`matoff:num`;n(seedoff-64),`muoff:num`;n seedoff,`seedoff:num`;n ctxoff,`ctxoff:num`;
    n woff,`woff:num`;n woff1,`woff1:num`;n tmpoff,`tmpoff:num`;n yoff,`yoff:num`;n ctoff,`ctoff:num`;
    mureg,`mureg:(riscvstate,int32)component`;index,`idx:(riscvstate,int32)component`] in
  let y=layout `mld_sign_y mld_poly_uniform_gamma1_19 seed (lanes*n)` in
  let w=mk_comb(layout `mld_sign_w lanes A`,y) in
  let w1=mk_comb(`mld_sign_w1 (mld_polyw1_pack_32 o mld_poly_decompose_hi_32) 128`,w) in
  let at=vsubst[y,`Y:num->int32`;w,`W:num->int32`;w1,`W1:num->byte`] in
  let exec=MLDSA_SIGNING_EXEC ("sign_commitment_"^string_of_int rows) (start,start+120) in
  let p k=vsubst[mk_small_numeral k,`k:num`] `word_add sp (word k):int32` in
  let ip k=vsubst[mk_small_numeral k,`k:num`] `word(pc+k):int32` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let choose label th args = MP_TAC(SPECL args th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     DISCH_THEN(X_CHOOSE_THEN(mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let call label args next =
    let s=mk_var("s"^string_of_int(next-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL (vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_sign_w] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int next) in
  let jump addr=RV32_JALR_STEP_TAC exec (ip addr) in
  prove(layout `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !sp pc rb. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_sub sp (word 4480),4480;word_add sp (word ctxoff),span]
                              [word pc,libmldsa_size;ea,el] ==>
      ?delta. !e n seed mu A. n<mld_max_signing_attempts lanes ==>
      let Y = mld_sign_y mld_poly_uniform_gamma1_19 seed (lanes*n) in
      let W = mld_sign_w lanes A Y in
      let W1 = mld_sign_w1 (mld_polyw1_pack_32 o mld_poly_decompose_hi_32) 128 W in ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
           read PC s=word(pc+headpc) /\ read SP s=sp /\ read mureg s=word_add sp (word muoff) /\ read idx s=(word n:int32) /\
           read(memory :> bytes(word_add sp (word seedoff),64)) s=seed /\
           read(memory :> bytes(word_add sp (word muoff),64)) s=mu /\
           (!i. i<matwords ==> read(memory :> bytes32(word_add (word_add sp (word matoff)) (word(4*i)))) s=A i) /\
           read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc+challengepc) /\ read RA s=word(pc+afterpc) /\
           C_ARGUMENTS [word_add sp (word ctxoff);word_add sp (word ctoff)] s /\
           (!i. i<ywords ==> read(memory :> bytes32(word_add (word_add sp (word yoff)) (word(4*i)))) s=Y i) /\
           (!i. i<wwords ==> read(memory :> bytes32(word_add (word_add sp (word woff)) (word(4*i)))) s=mld_polyvec_map mld_poly_decompose_lo_32 W i) /\
           (!i. i<packed ==> read(memory :> bytes8(word_add (word_add sp (word woff1)) (word i))) s=W1 i) /\
           read(memory :> bytes(word_add sp (word ctoff),ctlen)) s = num_of_bytelist(list_of_seq (mld_sign_ctilde rows 128 mu W1) ctlen) /\
           read events s=APPEND delta e /\
           memaccess_inbounds delta [word_sub sp (word 4480),4480;word_add sp (word ctxoff),span;
              word_add sp (word muoff),128;word_add sp (word matoff),matbytes;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;
              word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el] [word_sub sp (word 4480),4480;word_add sp (word ctxoff),span])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 4480),4480);memory :> bytes(word_add sp (word ctxoff),span)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h->
      LABEL_TAC "mask-c" (MATCH_MP (SPEC_ALL mask) h) THEN
      LABEL_TAC "matrix-c" (MATCH_MP (SPEC_ALL matrix) (CONJUNCT1 h)) THEN
      LABEL_TAC "hash-c" (MATCH_MP (SPEC_ALL hash) (CONJUNCT2 h))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    REMOVE_THEN "mask-c" (fun th->choose "mask" th [`sp:int32`;`pc:num`]) THEN
    REMOVE_THEN "matrix-c" (fun th->choose "matrix" th [p woff;p matoff;p yoff;p tmpoff;`pc:num`;`sp:int32`;ip (start+56)]) THEN
    choose "caddq" caddq [p woff;`pc:num`;`sp:int32`;ip (start+76)] THEN
    choose "pack" pack
      [p woff1;p woff;p tmpoff;`pc:num`;`sp:int32`;ip (start+120)] THEN
    REMOVE_THEN "hash-c" (fun th->choose "hash" th [`pc:num`;`sp:int32`;p (seedoff-64);`mc:int32`;`rb:int32`]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    call "mask" [`n:num`;`seed:num`;`rb:int32`] 1 THEN
    RV32_IMAGE_STEPS_TAC exec (2--14) THEN jump matrixpc 15 THEN
    call "matrix" [`A:num->int32`;y;`val(mf:int32)`;`val(rb:int32)`] 16 THEN
    RV32_IMAGE_STEPS_TAC exec (17--20) THEN jump caddqpc 21 THEN
    call "caddq" (at (layout `mld_polyvec_map mld_poly_invntt_tomont (mld_polyvec_matrix_pointwise_montgomery lanes A (mld_polyvec_map mld_poly_ntt Y))`)::imports) 22 THEN
    RV32_IMAGE_STEPS_TAC exec (23--32) THEN jump packpc 33 THEN call "pack" (w::imports) 34 THEN
    MP_TAC(SPECL [p woff1;n (128*rows);n (128*rows);`0`;w1;`s34:riscvstate`] MLDSA_SIGNING_SK_REGION) THEN
    ASM_REWRITE_TAC[mld_sign_w;ARITH;WORD_ADD_0;ADD_CLAUSES;ETA_AX] THEN DISCH_TAC THEN
    call "hash" [`mu:num`;w1] 35 THEN
    RULE_ASSUM_TAC(REWRITE_RULE(map (fun k->WORD_RULE(vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(4480-k),`q:num`]
      `word_sub sp (word k):int32=word_add (word_sub sp (word 4480)) (word q)`)) [16;32;96;320])) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_w] THEN
    REPEAT CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
