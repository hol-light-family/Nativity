(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let row=`word_add mat (word(4096*i)):int32` in
  let addr=prove(`!mat:int32 i j. word_add (word_add mat (word(4096*i))) (word(4*j)) =
    word_add mat (word(4*(1024*i+j)))`,REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC) in
  let coeff=CONV_RULE(DEPTH_CONV NUM_RED_CONV) (SPEC `4` MLD_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_COEFF) in
  let exec=MLDSA_SIGNING_EXEC "keypair_matrix_row44"
    (layout_range "mldsa44_polyvec_matrix_pointwise_montgomery_row_eager") in
  prove
   (`?trace. !e r mat b i (x:num->int32) (y:num->int32) pc ra mc ms rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ i<4 /\
     aligned 4 r /\ aligned 4 mat /\ aligned 4 b /\ aligned 4 ra /\
     ALL (nonoverlapping (r,1024)) [word_add mat (word(4096*i)),4096;b,4096;word pc,libmldsa_size] ==>
     ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
           read PC s=word(pc + mldsa44_polyvec_matrix_pointwise_montgomery_row_eager) /\ read RA s=ra /\ C_ARGUMENTS [r;mat;b;word i] s /\
           (!j. j<4096 ==> read(memory :> bytes32(word_add mat (word(4*j)))) s=x j) /\
           (!j. j<1024 ==> read(memory :> bytes32(word_add b (word(4*j)))) s=y j) /\ read events s=e)
      (\s. read PC s=ra /\ (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s=
              mld_polyvec_matrix_pointwise_montgomery 4 x y (256*i+j)) /\
           (?es. read events s=APPEND es e /\ es=trace r mat b i pc ra /\
             memaccess_inbounds es [word_add mat (word(4096*i)),4096;b,4096;r,1024] [r,1024]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,1024)])`,
    X_CHOOSE_THEN `dot:int32->int32->int32->num->int32->(32 address_uarch_event)list` (LABEL_TAC "dot")
      MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    EXISTS_TAC `\r mat b i pc ra. APPEND ((dot:int32->int32->int32->num->int32->(32 address_uarch_event)list) r (word_add mat (word(4096*i))) b pc ra)
       [EventJump(word(pc+0x96a8):int32,word(pc + mldsa44_polyvecl_pointwise_acc_montgomery),T)]` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 4 (word_add mat (word(4096*i)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec [1;2;3] THEN
    RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyvecl_pointwise_acc_montgomery):int32` 4 THEN
    SUBGOAL_THEN `!j. j<1024 ==> read(memory :> bytes32(word_add (word_add mat (word(4096*i))) (word(4*j)))) s4=x(1024*i+j)`
     ASSUME_TAC THENL [ASM_SIMP_TAC[addr;ARITH_RULE `i<4 /\ j<1024 ==> 1024*i+j<4096`];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD;ARITH_RULE `2 EXP 12=4096`]) THEN
    MLDSA_SPONGE_CALL_TAC exec "dot" [`read events s`;`r:int32`;row;`b:int32`;`\j. x(1024*i+j):int32`;`y:num->int32`;
      `pc:num`;`ra:int32`;`mc:num`;`ms:num`;`rb:num`] 5 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[coeff;MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`;GSYM APPEND_ASSOC;APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
