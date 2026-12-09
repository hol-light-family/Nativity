(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_xor_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/keccakf1600_xor_bytes.ml";;
needs "lib/riscv/keccak_xor.ml";;
needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "lib/riscv/full.ml";;
needs "lib/riscv/steps.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_xor_bytes_events.ml";;

let KECCAK_XOR_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
  rv32im_mlkem_multilevel_O2_mlkem_keccakf1600_xor_bytes_mc (layout_range "mlkem_keccakf1600_xor_bytes");;

let RV32_KECCAK_XOR_INBOUNDS = prove
 (`!n a d off len pc. n <= len ==>
      memaccess_inbounds (ENUMERATEL n (rv32_keccak_xor_iter a d off len pc))
                         [word_add a (word off),len; d,len] [word_add a (word off),len]`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rv32_keccak_xor_iter] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let RV32_XOR_INV =
 `\i s. read RA s = returnaddress /\ read A0 s = word_add a (word(off+len)) /\
    read A1 s = word_add d (word i) /\ read A4 s = word_add a (word(off+i)) /\
    read (memory :> bytes(d,len)) s = m /\
    read (memory :> bytes(a,off+i)) s =
      val(word_xor (S:1600 word) (word(2 EXP (8*off)*m))) MOD 2 EXP (8*(off+i)) /\
    read (memory :> bytes(word_add a (word(off+i)),200-(off+i))) s = val S DIV 2 EXP (8*(off+i)) /\
    read events s = APPEND (ENUMERATEL i (rv32_keccak_xor_iter a d off len pc))
       (CONS (EventJump(word(pc+0x6a28),word(pc+0x6a2c),F)) e)`;;
let RV32_XOR_INIT_TAC =
  EXISTS_TAC `rv32_keccak_xor_trace` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN KECCAK_EXEC_PRE_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; KECCAK_READ_STATE] THEN
  SUBGOAL_THEN `(word len:int32 = word 0 <=> len = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `off+len <= 200 ==> len < 2 EXP 32`]; ALL_TAC] THEN
  ASM_CASES_TAC `len = 0`;;
let RV32_XOR_EMPTY_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC KECCAK_XOR_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `m=0` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; WORD_XOR_0; rv32_keccak_xor_trace; ENUMERATEL; APPEND] THEN
  EXISTS_TAC `[EventJump(word(pc+0x6a54),returnaddress:int32,T);
               EventJump(word(pc+0x6a28),word(pc+0x6a54),T)]` THEN
  REWRITE_TAC[APPEND; memaccess_inbounds_def; ALL];;
let RV32_XOR_PROLOGUE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`a:int32`;`S:1600 word`;`m:num`;`off:num`;`s0:riscvstate`] RV32_XOR_START) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  RV32_IMAGE_STEPS_TAC KECCAK_XOR_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; GSYM WORD_ADD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;

let RV32_XOR_STEP_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+i:num`;`s0:riscvstate`] RV32_XOR_LOAD8) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`d:int32`;`len:num`;`m:num`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+(i+1):num`;`s0:riscvstate`] RV32_XOR_REST) THEN
  ASM_REWRITE_TAC[ARITH_RULE `off+i<=off+(i+1)`] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC KECCAK_XOR_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RV32_XOR_BRANCH];;

let MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_XOR_INIT_TAC THENL [RV32_XOR_EMPTY_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `len:num` `pc+0x6a38` `pc+0x6a54` RV32_XOR_INV THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; RV32_XOR_PROLOGUE_TAC;
    RV32_XOR_STEP_TAC THEN REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[]; CONV_TAC WORD_RULE; CONV_TAC WORD_RULE;
      RV32_XOR_EXTEND_TAC;
      REWRITE_TAC[ENUMERATEL_ADD1; rv32_keccak_xor_iter; GSYM APPEND_ASSOC; APPEND] THEN
      COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC KECCAK_XOR_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`a:int32`;`d:int32`;`S:1600 word`;`m:num`;`off:num`;`len:num`;`s1:riscvstate`]
                    RV32_XOR_FINAL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `rv32_keccak_xor_trace a d off len pc returnaddress` THEN
    ASM_REWRITE_TAC[rv32_keccak_xor_trace; GSYM APPEND_ASSOC; APPEND] THEN
    GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN
    ASM_SIMP_TAC[RV32_KECCAK_XOR_INBOUNDS; LE_REFL] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
