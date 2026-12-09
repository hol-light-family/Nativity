(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_32_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let mldsa_verify_internal_pack_row rows entry loop_head hint_entry hint_thm =
  let exec = MLDSA_SIGNING_EXEC ("verify_pack_row_" ^ string_of_int rows)
               (entry,entry+44) in
  let at = vsubst [mk_small_numeral rows,`rows:num`;
                   mk_small_numeral entry,`entry:num`;
                   mk_small_numeral (entry+44),`finish:num`;
                   mk_small_numeral loop_head,`loop_head:num`] in
  let addr offset = vsubst [mk_small_numeral offset,`offset:num`]
                           `word(pc+offset):int32` in
  prove
 (at `!pc sp d (x:num->int32) (y:num->int32) row.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ row<rows /\
    ALLPAIRS nonoverlapping [word_add sp (word 0x420),1024;d,128]
      [word pc,libmldsa_size;word_add sp (word 32),1024] /\
    nonoverlapping (d,128) (word_add sp (word 0x420),1024)
    ==> ?delta. !e mc mf mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read S4 s = word row /\
           read S5 s = d /\ read S6 s = word rows /\ read events s = e /\
           (!i. i<256 ==> read(memory :> bytes32(word_add sp (word(0x420+4*i)))) s = x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s = y i))
      (\s. read PC s = word(pc+(if row+1=rows then finish else loop_head)) /\
           read S4 s = word(row+1) /\ read S5 s = word_add d (word 128) /\
           (!i. i<128 ==> read(memory :> bytes8(word_add d (word i))) s =
             mld_polyw1_pack_32 (mld_poly_use_hint_32 x y) i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sp (word 0x420),1024;word_add sp (word 32),1024;d,128]
                                     [word_add sp (word 0x420),1024;d,128])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x420),1024);memory :> bytes(d,128)])`,
  let a = `word_add sp (word 0x420):int32` and h = `word_add sp (word 32):int32` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC hint_thm THEN
  DISCH_THEN(X_CHOOSE_THEN
    `hint_trace:int32->int32->num->int32->(num->int32)->(num->int32)->(32 address_uarch_event)list`
    (LABEL_TAC "hint")) THEN
  MP_TAC MLDSA_NATIVE_POLYW1_PACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  DISCH_THEN(X_CHOOSE_THEN `pack_trace:int32->int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "pack")) THEN
  ASM_CASES_TAC (at `row+1=rows`) THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--3) THEN RV32_JALR_STEP_TAC exec (addr hint_entry) 4 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s4:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC ~simps:[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] exec "hint"
    [`read events s`;a;h;`x:num->int32`;`y:num->int32`;`pc:num`;addr (entry+16);
      `mc:num`;`mf:num`;`mr:num`] 5 THEN
  RV32_IMAGE_STEPS_TAC exec (6--8) THEN RV32_JALR_STEP_TAC exec (addr
    (layout "mldsa_polyw1_pack_32")) 9 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s9:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC ~simps:[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] exec "pack"
    [`read events s`;`d:int32`;a;`mld_poly_use_hint_32 x y`;`pc:num`;addr (entry+32);
      `mc:num`;`mf:num`;`mr:num`] 10 THEN
  RV32_IMAGE_STEPS_TAC exec (11--13) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN (at `((word_add (word row) (word 1):int32) = word rows <=> row+1=rows)`) ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `row<rows ==> row+1<4294967296`)];ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;APPEND;GSYM APPEND_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  ((MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC)));;

let MLDSA_VERIFY_INTERNAL_65_PACK_ROW  = assuming_proofs (fun () ->
  mldsa_verify_internal_pack_row 6 0xf7d4 0xf720 (layout "mldsa65_poly_use_hint")
    MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_PACK_ROW  = assuming_proofs (fun () ->
  mldsa_verify_internal_pack_row 8 0x140e0 0x1402c (layout "mldsa87_poly_use_hint")
    MLDSA_NATIVE_POLY_USE_HINT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
