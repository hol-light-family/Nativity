(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

let MLDSA_SIGNING_POLY_ARITH_BOUNDS = prove
 (MLDSA_SIGNING_POLY_ARITH_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_signing_poly_arith_iter] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_poly_arithmetic "mldsa_poly_add" (layout "mldsa_poly_add") mld_poly_add;;

let MLDSA_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_poly_arithmetic "mldsa_poly_sub" (layout "mldsa_poly_sub") mld_poly_sub;;
