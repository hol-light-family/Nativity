(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA44_USE_HINT_BOUNDS = prove
 (MLDSA44_USE_HINT_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa44_use_hint_events] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]) THEN
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec = MLDSA_SIGNING_EXEC "verify_poly_use_hint_44" (layout_range "mldsa44_poly_use_hint") in
  let hi = REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE_HI
  and lo = REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE_LO in
  let normalize th = REWRITE_RULE[MLDSA_SIGNING_CMASK;hi;lo;word_ilt;
    BITBLAST_RULE `word_xor v (word 4294967295):int32 = word_not v`;IVAL_WORD_0] th in
  let branch = W(fun (asl,_) ->
    let decisions = filter (fun th -> forall (fun v -> type_of v <> `:riscvstate`) (frees(concl th)))
      (map snd asl) in
    MLDSA_SIGNING_BRANCH_TAC THEN MAP_EVERY ASSUME_TAC decisions) in
  let body =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*i)):int32) /\
                  aligned 4 (word_add h (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes32(word_add a (word(4*i)))) s0 = (x:num->int32) i /\
                  read(memory :> bytes32(word_add h (word(4*i)))) s0 = (y:num->int32) i /\
                  (!j. i+1<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s0 = x j)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL;ARITH_RULE `i+1<=j ==> i<=j`];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--23) THEN RULE_ASSUM_TAC normalize THEN
    let finish n =
      RV32_IMAGE_STEPS_TAC exec (n--(n+3)) THEN ENSURES_FINAL_STATE_TAC THEN
      SUBGOAL_THEN
        `(word_add (word_add h (word(4*i))) (word 4) = word_add h (word 1024):int32 <=>
          i+1=256) /\ (i+1<256 <=> ~(i+1=256))` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPECL [`i:num`;`h:int32`] MLDSA_RV32_POLY_LOOP_BRANCH) THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ARITH_RULE `i<256 ==> (i+1<256 <=> ~(i+1=256))`] THEN
          CONV_TAC TAUT;
          ASM_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`;
        TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
      ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `4*i+4=4*(i+1)`;
        ENUMERATEL_ADD1;mldsa44_use_hint_events;APPEND;GSYM APPEND_ASSOC] THEN
      ASM_CASES_TAC `i+1=256` THEN ASM_REWRITE_TAC[APPEND] THEN
      REWRITE_TAC[mld_poly_use_hint_88;mld_use_hint_88;LET_DEF;LET_END_DEF;
        ARITH_RULE `n<1 <=> n=0`;VAL_EQ_0;
        BITBLAST_RULE `word_add v (word 4294967253):int32 = word 0 <=> v=word 43`;
        BITBLAST_RULE `word_add v (word 4294967295):int32 = word_sub v (word 1)`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      REWRITE_TAC[WORD_AND_0;WORD_AND_NOT0;
        BITBLAST_RULE `word_and (word 4294967295) a:int32 = a`] in
    ASM_CASES_TAC `(y:num->int32) i=word 0` THENL
     [branch THEN finish 24;
      branch THEN RV32_IMAGE_STEPS_TAC exec (24--28) THEN RULE_ASSUM_TAC normalize THEN
      ASM_CASES_TAC `&0 < ival(mld_decompose_lo_88 ((x:num->int32) i))` THENL
       [branch THEN RV32_IMAGE_STEPS_TAC exec (29--33) THEN
        ASM_CASES_TAC `mld_decompose_hi_88 ((x:num->int32) i)=word 43` THEN finish 34;
        branch THEN
        ASM_CASES_TAC `mld_decompose_hi_88 ((x:num->int32) i)=word 0` THEN
        RV32_IMAGE_STEPS_TAC exec [29] THEN branch THEN
        RV32_IMAGE_STEPS_TAC exec [30;31] THEN finish 32]] in
  EXISTS_TAC `\a h pc ra x y. CONS (EventJump(word(pc+0x7f70),ra:int32,T))
     (APPEND (ENUMERATEL 256 (mldsa44_use_hint_events a h pc x y))
       [EventJump(word(pc+0x7ec4),word(pc+0x7eec),T)])` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  W(fun (_,g) -> let s,pre=dest_abs(el 1(snd(strip_comb g))) in
    let load=`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
    MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0x7eec` `pc+0x7f70`
    `\i s. read RA s = ra /\ read A0 s = word_add a (word(4*i)) /\
           read A1 s = word_add h (word(4*i)) /\ read A2 s = word_add h (word 1024) /\
           read A3 s = word 43 /\ read A4 s = word 4190208 /\ read A5 s = word 11275 /\
           read A6 s = word 4294776832 /\ read A7 s = word 4286586879 /\
           (!j. j<256 ==> read(memory :> bytes32(word_add h (word(4*j)))) s = y j) /\
           (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add a (word(4*j)))) s = mld_poly_use_hint_88 x y j) /\
           read events s = APPEND (ENUMERATEL i (mldsa44_use_hint_events a h pc x y))
             (CONS (EventJump(word(pc+0x7ec4),word(pc+0x7eec),T)) e)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    body;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;GSYM APPEND_ASSOC;APPEND] THEN
    GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
    REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
    ((DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
     MATCH_MP_TAC MLDSA44_USE_HINT_BOUNDS THEN ARITH_TAC)]);;
