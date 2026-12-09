(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_rows_44_spec.ml";;

let MLDSA_SIGN44_HINT_X_ROW = prove
 (MLDSA_SIGN44_HINT_X_ROW_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sign_hint_x] THEN
  ASM_SIMP_TAC[ARITH_RULE `row<4 /\ i<256 ==> 256*row+i<256*4`;DIV_MULT_ADD;MOD_MULT_ADD;MOD_LT;DIV_LT;ARITH;ADD_CLAUSES]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROWS  =
  map mldsa_sign44_hint_rows (0--8);;
