(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_values_spec.ml";;

let RV32_ENC_MATRIX_VALUE = prove
 (RV32_ENC_MATRIX_VALUE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j q i. j<k /\ q<k /\ i<256 ==>
       mlkem_sample_ntt(APPEND rho [word q;word j]) i IN ring_carrier mlkem_zq` ASSUME_TAC THENL
   [REWRITE_TAC[IN_MLKEM_ZQ] THEN ASM_MESON_TAC[RV32_KEYPAIR_MATRIX_BOUNDS];ALL_TAC] THEN
  REWRITE_TAC[rv32_enc_matrix_value] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `i DIV 256<k /\ i MOD 256<256` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `i<256*k ==> i DIV 256<k`;ARITH_RULE `i MOD 256<256`];ALL_TAC] THEN
    ASM_SIMP_TAC[RV32_KEYPAIR_CANONICAL_WORD] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_MLKEM_ZQ] o SPECL[`i DIV 256`;`q:num`;`i MOD 256`] o check(free_in `ring_carrier mlkem_zq` o concl)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ARITH;ADD_CLAUSES;RV32_KEYPAIR_CANONICAL_WORD]]);;

let RV32_ENC_MATRIX_K2_FLAT = rv32_enc_matrix_k2_flat_rule RV32_ENC_MATRIX_K2_FULL;;
