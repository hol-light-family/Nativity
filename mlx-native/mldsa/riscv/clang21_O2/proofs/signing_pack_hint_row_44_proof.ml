(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_row_44_spec.ml";;

let MLDSA_SIGN_HINT_NEXT_FITS = prove
 (MLDSA_SIGN_HINT_NEXT_FITS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_hint_count] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_STEP  =
  map mldsa_sign44_hint_row_step (0--3);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_SCAN  =
  map mldsa_sign44_hint_row_scan (0--3);;
