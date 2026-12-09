(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/steps.ml";;
needs "riscv/proofs/consttime.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_events.ml";;

needs "mlkem/riscv/lib/poly_loop.ml";;

let RV32_POLY_REDUCE_INBOUNDS = prove
 (`!n a pc. n <= 256 ==>
      memaccess_inbounds (ENUMERATEL n (rv32_poly_reduce_loop_events a pc))
                         [a,512] [a,512]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_poly_reduce_loop_events] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let RV32_POLY_REDUCE_CORE_TRACE_STMT =
 `!e a x pc. aligned 2 a /\ nonoverlapping (word pc,104) (a,512)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc /\
              read PC s = word pc /\ C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = word(pc + 100) /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329) /\
              read events s =
                APPEND (ENUMERATEL 256 (rv32_poly_reduce_loop_events a pc)) e)
         (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7] ,,
          MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,512)])`;;

(* The RV32 conditional addition selects with XOR and a sign mask. Put the
   two multiply-adds in the operand order used by the shared Barrett lemma. *)

let RV32_POLY_REDUCE_CONDADD = prove
 (`!w:int32.
    word_zx (word_xor
      (word_and (word_xor (word_add w (word 3329)) w)
        (word_ushr (word_sub (word 0)
          (word_ushr (word_ishr (word_shl w 16) 16) 16)) 16)) w):int16 =
    word_add (word_zx w) (word_and (word_ishr (word_zx w) 15) (word 3329))`,
  BITBLAST_TAC);;

let RV32_POLY_REDUCE_BARRED = REWRITE_RULE
 [WORD_RULE `word_add (word 33554432) (word_mul y (word 20159)):int32 =
             word_add (word_mul y (word 20159)) (word 33554432)`;
  WORD_RULE `word_add (word_sx (x:int16)) (word_mul y (word 4294963967)):int32 =
             word_add (word_mul y (word 4294963967)) (word_sx x)`]
 BARRED_SCALAR;;

let RV32_POLY_REDUCE_CORE_TRACE = prove
 (RV32_POLY_REDUCE_CORE_TRACE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` `pc + 24` `pc + 100`
   `\i s. read A0 s = word_add a (word(2 * i)) /\
          read A1 s = word_add a (word 512) /\
          read A2 s = word 33554432 /\ read A3 s = word 20159 /\
          read A4 s = word 4294963967 /\
          (!j. j < i ==> ival(read (memory :> bytes16
                 (word_add a (word(2 * j)))) s) = ival(x j) rem &3329) /\
          (!j. i <= j /\ j < 256 ==> read (memory :> bytes16
                 (word_add a (word(2 * j)))) s = x j) /\
          read events s =
            APPEND (ENUMERATEL i (rv32_poly_reduce_loop_events a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; LT; LE_0];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 2 (word_add a (word(2 * i)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN
      ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes16 (word_add a (word(2 * i)))) s0 = x i /\
      (!j. i + 1 <= j /\ j < 256 ==>
           read (memory :> bytes16 (word_add a (word(2 * j)))) s0 = x j)`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN STRIP_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC (1--19) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RV32_POLY_ADVANCE_256] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[RV32_POLY_REDUCE_CONDADD; RV32_POLY_REDUCE_BARRED;
                  BARRED_CONDADD_REM];
      REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC;
                  rv32_poly_reduce_loop_events; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT = prove
 (MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (ISPEC `read events:riscvstate->(32 address_uarch_event)list`
                      ENSURES_ANY_INITIAL) THEN
  X_GEN_TAC `e:(32 address_uarch_event)list` THEN
  MP_TAC(SPECL [`e:(32 address_uarch_event)list`; `a:int32`;
                `x:num->int16`; `pc:num`] RV32_POLY_REDUCE_CORE_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
  SIMP_TAC[]);;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_CORRECT_STMT,
  RISCV_ADD_RETURN_NOSTACK_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC
    MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT);;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT,
  EXISTS_TAC `\a pc ra.
    CONS (EventJump (word(pc + 100),ra:int32,T))
         (ENUMERATEL 256 (rv32_poly_reduce_loop_events a pc))` THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`e:(32 address_uarch_event)list`; `a:int32`;
                `x:num->int16`; `pc:num`] RV32_POLY_REDUCE_CORE_TRACE) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS] THEN
  RISCV_BIGSTEP_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC "s1" THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `CONS (EventJump (word(pc + 100),returnaddress:int32,T))
                   (ENUMERATEL 256 (rv32_poly_reduce_loop_events a pc))` THEN
  REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
  CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    MATCH_MP_TAC RV32_POLY_REDUCE_INBOUNDS THEN ARITH_TAC]);;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_SAFE_STMT,
  MP_TAC MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f_events:int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "full")) THEN
  EXISTS_TAC `f_events:int32->num->int32->(32 address_uarch_event)list` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC (ISPEC
    `\s:riscvstate. \j:num. read (memory :> bytes16(word_add a (word(2 * j)))) s`
    ENSURES_ANY_INITIAL) THEN X_GEN_TAC `x:num->int16` THEN
  REMOVE_THEN "full" (MP_TAC o SPECL
   [`e:(32 address_uarch_event)list`; `a:int32`; `x:num->int16`;
    `pc:num`; `returnaddress:int32`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
  SIMP_TAC[FUN_EQ_THM]);;
