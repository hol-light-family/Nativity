(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyt1_unpack_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_unpack_pk_t1 level entry rows =
  let n = mk_small_numeral in
  let at = vsubst[n entry,`entry:num`;n rows,`rows:num`] in
  let source = `word_add pk (word(32+320*row)):int32` in
  let address = prove
   (`word_add (word_add pk (word_add (word(2 EXP 8 * row)) (word(2 EXP 6 * row)))) (word 32):int32 =
     word_add pk (word(32+320*row))`,
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC WORD_RULE) in
  let exec = MLDSA_SIGNING_EXEC ("verify_unpack_pk_t1_" ^ level) (entry,entry+28) in
  prove
  (at `!d pk row pc ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 4 d /\ aligned 4 ra /\ row<rows /\
    nonoverlapping (d,1024) (word pc,libmldsa_size) /\
    nonoverlapping (d,1024) (word_add pk (word(32+320*row)),320)
    ==> ?delta. !e (key:num->byte) cp ms rb.
    ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ C_ARGUMENTS [d;pk;word row] s /\
           (!j. j<320 ==> read(memory :> bytes8(word_add (word_add pk (word(32+320*row))) (word j))) s =
                       key(32+320*row+j)) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s =
                      mld_polyt1_unpack (\k. key(32+320*row+k)) j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add pk (word(32+320*row)),320;d,1024] [d,1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,1024)])`,
  X_CHOOSE_THEN `trace:int32->int32->num->int32->(32 address_uarch_event)list` (LABEL_TAC "unpack")
    MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_polyt1_unpack):int32` 7 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD;address]) THEN
  MLDSA_SPONGE_CALL_TAC exec "unpack"
    [`read events s`;`d:int32`;source;`\k. key(32+320*row+k):byte`;
     `pc:num`;`ra:int32`;`cp:num`;`ms:num`;`rb:num`] 8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_UNPACK_PK_T1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_pk_t1 "44" (layout "mldsa44_unpack_pk_t1") 4);;

let MLDSA_NATIVE_UNPACK_PK_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_pk_t1 "65" (layout "mldsa65_unpack_pk_t1") 6);;

let MLDSA_NATIVE_UNPACK_PK_T1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_pk_t1 "87" (layout "mldsa87_unpack_pk_t1") 8);;
