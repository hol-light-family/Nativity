(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_short_spec.ml";;

let MLDSA_RV32_ABSORB_SHORT = prove
 (MLDSA_RV32_ABSORB_SHORT_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (8*pos) * M < 2 EXP (8*rate)` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (8*(pos+len))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LEFT_ADD_DISTRIB;EXP_ADD;LT_MULT_LCANCEL;EXP_EQ_0;ARITH_EQ];
      REWRITE_TAC[LE_EXP;ARITH] THEN ASM_ARITH_TAC];ALL_TAC] THEN
  ASM_SIMP_TAC[mld_keccak_absorb;LET_DEF;LET_END_DEF;DIV_LT;MOD_LT;mld_keccak_absorb_blocks;
               MULT_CLAUSES;EXP;DIV_1]);;

let MLDSA_SHAKE128_ABSORB_SHORT_IMAGE_FULL  =
  mldsa_rv32_absorb_short "mldsa_shake128_absorb" (layout "mldsa_shake128_absorb") 168;;

let MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL  =
  mldsa_rv32_absorb_short "mldsa_shake256_absorb" (layout "mldsa_shake256_absorb") 136;;
