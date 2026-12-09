(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row_87_spec.ml";;

let mldsa_verify_internal_row_dot level rows cols depth entry ret target zoff dot =
  let at = vsubst (List.map (fun (n,t) -> mk_small_numeral n,t)
    [rows,`rows:num`; cols,`cols:num`; depth,`depth:num`; entry,`entry:num`;
     ret,`ret:num`; target,`target:num`; zoff,`zoff:num`;
     rows*cols*256,`total:num`; cols*256,`width:num`; cols*1024,`stride:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_row_dot_" ^ string_of_int level) (entry,ret) in
  let row_cases = ARITH_RULE (mk_imp(at `row<rows`,
    end_itlist (curry mk_disj)
      (List.init rows (fun i -> mk_eq(`row:num`,mk_small_numeral i))))) in
  prove
 (at `!pc sp row. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ row<rows /\
    nonoverlapping (word_add sp (word 0x420),1024) (word pc,libmldsa_size) /\
    nonoverlapping (word_sub sp (word depth),depth) (word pc,libmldsa_size)
    ==> ?delta. !e matrix z mc ms rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
          read PC s = word(pc+entry) /\ read SP s = sp /\ read S4 s = word row /\
          (!i. i<total ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s = matrix i) /\
          (!i. i<width ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = z i) /\
          read events s = e)
     (\s. read PC s = word(pc+ret) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*i)))) s =
                 mld_polyvec_matrix_pointwise_montgomery cols matrix z (256*row+i)) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add (word_add sp (word 0x820)) (word(stride*row)),stride;
                                   word_add sp (word zoff),stride;
                                   word_add sp (word 0x420),1024;word_sub sp (word depth),depth]
                                  [word_add sp (word 0x420),1024;word_sub sp (word depth),depth])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x420),1024);
                                                 memory :> bytes(word_sub sp (word depth),depth)])`,
  let dst = `word_add sp (word 0x420):int32`
  and mat = `word_add sp (word 0x820):int32`
  and vec = at `word_add sp (word zoff):int32` in
  X_CHOOSE_THEN `trace:int32->int32->int32->num->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "dot")
    dot THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`]
     MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--8) THEN RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) 9 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_add (word_add sp (word 2047)) (word 33):int32 = word_add sp (word 0x820)`]) THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s9:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let oldevents = `read events (s9:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th))=oldevents) then failwith "events";
    REMOVE_THEN "dot" (MP_TAC o REWRITE_RULE[th] o SPECL
     [oldevents;dst;mat;vec;`row:num`;`matrix:num->int32`;`z:num->int32`;
      `pc:num`; `sp:int32`;at `word(pc+ret):int32`;`mc:num`;`ms:num`;`rb:num`])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
     (MP_TAC row_cases THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC (DEPTH_CONV NUM_REDUCE_CONV) THEN NONOVERLAPPING_TAC));
    ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`] THEN
  RISCV_BIGSTEP_TAC exec "s10" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_ROW_DOT  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_dot 65 6 5 16 0xf720 0xf744
    (layout "mldsa65_polyvec_matrix_pointwise_montgomery_row_eager") 0x8420
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_ROW_DOT  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_dot 87 8 7 48 0x1402c 0x14050
    (layout "mldsa87_polyvec_matrix_pointwise_montgomery_row_eager") 0xec20
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
