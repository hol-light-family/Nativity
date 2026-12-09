(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_frombytes_spec.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/full.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_frombytes_events.ml";;

let FROMBYTES_LANES_STMT =
  `!n i.
     word_zx(word_join
              (word_subword (word((n DIV 2 EXP (24 * i + 8)) MOD 256):byte)
                            (0,4):4 word)
              (word((n DIV 2 EXP (24 * i)) MOD 256):byte):12 word):int16 =
     word((n DIV 2 EXP (24 * i)) MOD 4096) /\
     word_zx(word_join
              (word((n DIV 2 EXP (24 * i + 16)) MOD 256):byte)
              (word_subword (word((n DIV 2 EXP (24 * i + 8)) MOD 256):byte)
                            (4,4):4 word):12 word):int16 =
     word((n DIV 2 EXP (24 * i + 12)) MOD 4096)`;;

let FROMBYTES_LANES = prove
 (FROMBYTES_LANES_STMT,
  let rule = GEN_ALL o CONV_RULE NUM_REDUCE_CONV o SPEC_ALL in
  let l1 = rule(SPECL [`m:num`; `16`; `16`] MOD_MOD)
  and l2 = rule(GSYM(SPECL [`m:num`; `16`; `16`] DIV_MOD))
  and l3 = rule(SPECL [`m:num`; `256`; `16`] DIV_DIV)
  and l4 = rule(GSYM(SPECL [`m:num`; `4096`; `16`] DIV_DIV))
  and l5 = rule(GSYM(SPECL [`m:num`; `256`; `16`] MOD_MULT_MOD))
  and l6 = rule(GSYM(SPECL [`m:num`; `16`; `256`] MOD_MULT_MOD)) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`n DIV 2 EXP (24 * i)`,`m:num`) THEN
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_JOIN;
     VAL_WORD_SUBWORD; VAL_WORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL; DIV_1; l1; l2; l3] THEN
  REWRITE_TAC[l4] THEN REWRITE_TAC[l5; l6; MOD_MOD_REFL]);;

let POLY_FROMBYTES_LOOP_BRANCH = prove
 (`!i (r:int32). i < 128
      ==> (~(word_add (word_add r (word (4 * i + 2))) (word 4) =
             word_add r (word 514)) <=> i + 1 < 128)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_RULE
   `word_add (word_add r (word (4 * i + 2))) (word 4):int32 =
    word_add r (word (4 * i + 6))`] THEN
  REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 128 ==> 4 * i + 6 < 2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let POLY_FROMBYTES_LOOP_INBOUNDS = prove
 (`!n a r pc. n <= 128 ==>
    memaccess_inbounds (ENUMERATEL n (rv32_poly_frombytes_clang21_O2_loop_events a r pc))
                       [a,384; r,512] [r,512]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_poly_frombytes_clang21_O2_loop_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL_STMT,
  EXISTS_TAC `rv32_poly_frombytes_clang21_O2_events` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI; C_ARGUMENTS;
              NONOVERLAPPING_CLAUSES; ALL] THEN REPEAT STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `128` `pc + 12` `pc + 68`
   `\i s. read RA s = returnaddress /\ read A0 s = word_add r (word 514) /\
          read A1 s = word_add a (word(3 * i + 2)) /\
          read A2 s = word_add r (word(4 * i + 2)) /\
          read (memory :> bytes(a,384)) s = n /\
          (!j. j < 2 * i ==> read(memory :> bytes16(word_add r (word(2 * j)))) s =
                             word((n DIV 2 EXP (12 * j)) MOD 2 EXP 12)) /\
          read events s = APPEND (ENUMERATEL i (rv32_poly_frombytes_clang21_O2_loop_events a r pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ENUMERATEL; APPEND; LT];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 2 (word_add r (word(4 * i + 2)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [`a:int32`; `384`; `n:num`; k; `s0:riscvstate`]
                   READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC])
     [`3 * i`; `3 * i + 1`; `3 * i + 2`] THEN
    RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_EXEC (1--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POLY_FROMBYTES_LOOP_BRANCH] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE
       `j < 2 * (i + 1) <=> j < 2 * i \/ j = 2 * i \/ j = 2 * i + 1`] THEN
      REWRITE_TAC[TAUT `(p \/ q \/ r ==> s) <=>
                        (p ==> s) /\ (q ==> s) /\ (r ==> s)`;
                  FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `2 * 2 * i = 4 * i`;
                  ARITH_RULE `2 * (2 * i + 1) = 4 * i + 2`] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM FROMBYTES_LANES] THEN
      CONJ_TAC THEN BYTES_BITBLAST_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC (ONCE_DEPTH_CONV RV32_OFFSET_CONV) THEN
    REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; rv32_poly_frombytes_clang21_O2_loop_events; APPEND] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    CONV_TAC NUM_REDUCE_CONV THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `rv32_poly_frombytes_clang21_O2_events a r pc returnaddress` THEN
    REWRITE_TAC[rv32_poly_frombytes_clang21_O2_events; APPEND] THEN
    GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      MATCH_MP_TAC POLY_FROMBYTES_LOOP_INBOUNDS THEN ARITH_TAC]]);;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL);;
