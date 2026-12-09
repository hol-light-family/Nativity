(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_44_spec.ml";;
needs "lib/riscv/image_lift.ml";;

let MLDSA_SIGNING_CMASK = prove
 (MLDSA_SIGNING_CMASK_STMT,
  REWRITE_TAC[mld_ct_cmask_neg;GSYM MSB_IVAL;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN BITBLAST_TAC);;

let MLDSA_SIGNING_DECOMPOSE_HI = prove
 (MLDSA_SIGNING_DECOMPOSE_HI_STMT,
  REWRITE_TAC[LET_DEF;LET_END_DEF;mld_decompose_hi_88;mld_ct_sel;
    WORD_RULE `word_add (word_mul (word_add f (word 744)) (word 11275)) (word 8):int32 =
               word_add (word_mul f (word 11275)) (word 8388608)`;
    BITBLAST_RULE `word_and g (word_not b):int32 = word_xor g (word_and b (word_xor (word 0) g))`]);;

let MLDSA_SIGNING_DECOMPOSE_LO = prove
 (MLDSA_SIGNING_DECOMPOSE_LO_STMT,
  REWRITE_TAC[LET_DEF;LET_END_DEF;mld_decompose_lo_88;mld_ct_sel;
    GSYM(WORD_REDUCE_CONV `word_neg(word 190464):int32`);
    GSYM(WORD_REDUCE_CONV `word_neg(word 8380417):int32`);
    WORD_RULE `word_add (word_mul h (word_neg(word 190464))) v:int32 = word_sub v (word_mul (word_mul h (word 2)) (word 95232))`;
    WORD_RULE `word_add a (word_neg(word 8380417)):int32 = word_sub a (word 8380417)`;WORD_AND_SYM;WORD_XOR_SYM]);;

let MLDSA_SIGNING_DECOMPOSE_BOUNDS = prove
 (MLDSA_SIGNING_DECOMPOSE_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_signing_decompose_iter] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_poly_decompose_44" (layout_range "mldsa44_poly_decompose") in
  let hi=REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE_HI
  and lo=REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE_LO in
  EXISTS_TAC `\h a pc ra. CONS (EventJump(word(pc+0x7e9c),ra:int32,T))
                             (ENUMERATEL 256 (mldsa_signing_decompose_iter h a pc))` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  W(fun (_,g) -> let s,pre=dest_abs(el 1(snd(strip_comb g))) in
    let load=`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
    MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0x7e1c` `pc+0x7e9c`
    `\i s. read RA s = ra /\ read A0 s = word_add h (word(4*i)) /\ read A1 s = word_add a (word(4*i)) /\
           read A2 s = word_add h (word 1024) /\ read A3 s = word 43 /\ read A4 s = word 11275 /\
           read A5 s = word 4294776832 /\ read A6 s = word 4286586879 /\ read A7 s = word 4190208 /\
           (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add h (word(4*j)))) s = mld_poly_decompose_hi_88 x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add a (word(4*j)))) s = mld_poly_decompose_lo_88 x j) /\
           read events s = APPEND (ENUMERATEL i (mldsa_signing_decompose_iter h a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 4 (word_add h (word(4*i)):int32) /\ aligned 4 (word_add a (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes32(word_add a (word(4*i)))) s0 = (x:num->int32) i` ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `!j. i+1<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s0 = (x:num->int32) j` ASSUME_TAC THENL
      [ASM_SIMP_TAC[ARITH_RULE `i+1<=j ==> i<=j`];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--32) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN REPEAT CONJ_TAC THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    REWRITE_TAC[ENUMERATEL_ADD1;mldsa_signing_decompose_iter;APPEND;GSYM APPEND_ASSOC;
      ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
    ASM_REWRITE_TAC[mld_poly_decompose_hi_88;mld_poly_decompose_lo_88;MLDSA_SIGNING_CMASK;
      BITBLAST_RULE `word_xor v (word 4294967295):int32 = word_not v`;hi;lo] THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[]);
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
    CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC MLDSA_SIGNING_DECOMPOSE_BOUNDS THEN ARITH_TAC]]);;
