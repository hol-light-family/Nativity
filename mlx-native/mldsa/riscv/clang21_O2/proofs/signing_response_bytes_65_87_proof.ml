(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_bytes_65_87_spec.ml";;

let MLDSA_SIGN_WIDE_PACK_Z_ROW = prove
 (MLDSA_SIGN_WIDE_PACK_Z_ROW_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_polyz_pack_19] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!k. k<2 ==> mld_poly_of (mld_polyvec z) r (2*(j DIV 5)+k) = z r (2*(j DIV 5)+k)` MP_TAC THENL
   [SUBGOAL_THEN `j DIV 5 <128` ASSUME_TAC THENL [ASM_SIMP_TAC[RDIV_LT_EQ;ARITH];ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN SUBGOAL_THEN `2*(j DIV 5)+k<256` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[mld_poly_of;mld_polyvec;DIV_MULT_ADD;MOD_MULT_ADD;ARITH;DIV_LT;MOD_LT;ADD_CLAUSES];
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;

let MLDSA_SIGN65_RESPONSE_ENCODING  =
  mldsa_sign_wide_encoding 6 5 48 55;;

let MLDSA_SIGN87_RESPONSE_ENCODING  =
  mldsa_sign_wide_encoding 8 7 64 75;;
