(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_unpack_z_44_spec.ml";;

let MLDSA44_POLYVECL_UNPACK_Z_FULL = prove
 (MLDSA44_POLYVECL_UNPACK_Z_FULL_STMT,
  let exec =
    let entry = rv32im_mldsa_multilevel_O2_mldsa44_polyvecl_unpack_z_offset in
    RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
      rv32im_mldsa_multilevel_O2_mldsa44_polyvecl_unpack_z_mc
      (entry,entry+rv32im_mldsa_multilevel_O2_mldsa44_polyvecl_unpack_z_size) in
  let n = mk_small_numeral in
  let offset r k = list_mk_icomb "word_add" [r;mk_comb(`word:num->int32`,n k)] in
  let callee j next =
    let input = offset `a:int32` (576*j) and output = offset `d:int32` (1024*j) in
    let state = mk_var("s" ^ string_of_int(next-1),`:riscvstate`) in
    let xs = if j=0 then `x:num->byte` else vsubst [n(576*j),`k:num`] `\i:num. (x:num->byte)(k+i)` in
    let view = vsubst [input,`p:int32`;xs,`src_bytes:num->byte`;state,`s:riscvstate`]
      `!i. i<576 ==> read(memory :> bytes8(word_add (p:int32) (word i))) (s:riscvstate) = (src_bytes:num->byte) i` in
    SUBGOAL_THEN (rhs(concl((DEPTH_CONV BETA_CONV THENC REWRITE_CONV[WORD_ADD_0;ADD_CLAUSES]) view))) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      FIRST_ASSUM (fun th ->
        if is_forall(concl th) && rand(lhand(snd(dest_forall(concl th)))) = `2304`
        then MATCH_MP_TAC th else failwith "full packed vector") THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "scalar" (fun th -> RV32_IMAGE_CALL_TAC exec MLDSA44_POLYZ_UNPACK_SEGMENT_CODE th
        [`read events s`;rhs(concl(REWRITE_CONV[WORD_ADD_0] output));
         rhs(concl(REWRITE_CONV[WORD_ADD_0] input));xs;`pc + mldsa44_polyz_unpack`;`read RA s`] next) in
  X_CHOOSE_THEN `f:int32->int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "scalar") MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`d:int32`;`a:int32`] THEN WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;
    WORD_RULE `word_sub (word_add base (word 16)) (word 16):int32 = base`] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`mc:num`;`mf:num`;`mr:num`] [`S0`;`S1`] THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyz_unpack):int32` 8 THEN
  callee 0 9 THEN
  RV32_IMAGE_STEPS_TAC exec (10--12) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyz_unpack):int32` 13 THEN
  callee 1 14 THEN
  RV32_IMAGE_STEPS_TAC exec (15--18) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyz_unpack):int32` 19 THEN
  callee 2 20 THEN
  RV32_IMAGE_STEPS_TAC exec (21--27) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyz_unpack):int32` 28 THEN
  callee 3 29 THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC `4` POLYVEC_JOIN)) THEN
    REWRITE_TAC[mld_polyvec_unpack;mld_polyvec] THEN
    SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;ARITH_RULE `~(256=0)`;ARITH_RULE `i<256 ==> i DIV 256=0`;MOD_LT;ADD_CLAUSES] THEN
    POLYVEC_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ETA_AX]) THEN
    ASM_REWRITE_TAC[ETA_AX];
    MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
