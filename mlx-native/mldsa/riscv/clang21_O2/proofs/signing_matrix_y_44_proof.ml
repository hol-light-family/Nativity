(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_44_spec.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_matrix_y_44"
    (layout_range "mldsa44_polyvec_matrix_pointwise_montgomery_yvec_eager") in
  let imports=[`val(mc:int32)`;`ms:num`;`rb:num`] in
  let n=mk_small_numeral in
  let sites=[0x96e8;0x96f4;0x9708;0x971c;0x9738;0x9750;0x9774] in
  let call k target label args =
    let site=el k sites and prev=if k=0 then 0x96a8 else el(k-1) sites in
    let step a=(a-layout "mldsa44_polyvec_matrix_pointwise_montgomery_yvec_eager")/4+k+1 in
    RV32_IMAGE_STEPS_TAC exec (step(prev+4)--(step site-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n target,`va:num`] `word(pc+va):int32`) (step site) THEN
    MLDSA_SPONGE_CALL_TAC exec label args (step site+1) in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let mat = `mld_polyvec_matrix_pointwise_montgomery 4 A (mld_polyvec_map mld_poly_ntt Y)` in
  let row j=if j=0 then `A:num->int32` else vsubst[n(1024*j),`off:num`] `\k. (A:num->int32)(off+k)` in
  let off j a = if j=0 then a else vsubst[n j,`off:num`;a,`a:int32`] `word_add a (word off):int32` in
  let dot j=call (j+2) (layout "mldsa44_polyvecl_pointwise_acc_montgomery") "dot"
    ([`read events s`;off(1024*j) `r:int32`;off(4096*j) `a:int32`;`tmp:int32`;
    row j;`mld_polyvec_map mld_poly_ntt Y`;`pc:num`;`read RA s`] @ imports) in
  let cols=map (fun j -> REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPECL [`4`;`A:num->int32`;`mld_polyvec_map mld_poly_ntt Y`;n j]
      MLD_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_COEFF))) (0--3) in
  let stack=WORD_RULE `word_sub (word_add sp (word 96)) (word 96):int32=sp` in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->witness "copy" (MATCH_MP (SPEC_ALL MLDSA_SIGNING_COPY_POLYVEC_44_FULL) h)) THEN
  witness "ntt" MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "inv" MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "dot" MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  MAP_EVERY X_GEN_TAC [`r:int32`;`a:int32`;`y:int32`;`tmp:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN REWRITE_TAC[stack;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`] THEN
  MAP_EVERY (fun j ->
    let off=n(1024*j) in
    SUBGOAL_THEN (vsubst[off,`q:num`]
      `!k. k<1024 ==> read(memory :> bytes32(word_add (word_add a (word(4*q))) (word(4*k)))) s0 = (A:num->int32)(q+k)`)
      (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THENL
       [REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM LEFT_ADD_DISTRIB] THEN
        ASM_SIMP_TAC[ARITH_RULE(vsubst[off,`q:num`] `k<1024 ==> q+k<4096`)];ALL_TAC]) (0--3) THEN
  call 0 (layout "plt_memcpy") "copy"
    [`read events s`;`tmp:int32`;`y:int32`;`Y:num->int32`;`pc:num`;
                           `ms:num`;`rb:num`;`read SP s`;`read RA s`] THEN
  call 1 (layout "mldsa44_polyvecl_ntt") "ntt"
    ([`read events s`;`tmp:int32`;`Y:num->int32`;`pc:num`] @ imports @
    [`read SP s`;`read RA s`]) THEN
  MAP_EVERY dot (0--3) THEN
  SUBGOAL_THEN `!i. i<1024 ==> read(memory :> bytes32(word_add r (word(4*i)))) s48 =
                                 mld_polyvec_matrix_pointwise_montgomery 4 A (mld_polyvec_map mld_poly_ntt Y) i` ASSUME_TAC THENL
   [POLYVEC_JOIN_TAC 4 THEN ASM_SIMP_TAC(cols @ mldsa_vec_word_offsets 4);ALL_TAC] THEN
  call 6 (layout "mldsa44_polyveck_invntt_tomont") "inv" ([`read events s`;`r:int32`;
    mat;`pc:num`] @ imports @ [`read SP s`;`read RA s`]) THEN
  let norm=WORD_RULE `(word_sub (word_add sp (word 96)) (word 64):int32 = word_add sp (word 32)) /\
                        (word_sub (word_add sp (word 64)) (word 64):int32 = sp)` in
  RULE_ASSUM_TAC(REWRITE_RULE[norm]) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(32 address_uarch_event)list`))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[norm] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
