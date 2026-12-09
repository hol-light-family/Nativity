(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_matrix_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_MATRIX = prove
 (MLDSA_VERIFY_INTERNAL_65_MATRIX_STMT,
  MLDSA_VERIFY_EAGER_MATRIX_CALL_TAC "verify_internal_65_matrix_call"
    0xf6c4 (layout "mldsa65_polyvec_matrix_expand_eager")
    MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_MATRIX = prove
 (MLDSA_VERIFY_INTERNAL_87_MATRIX_STMT,
  MLDSA_VERIFY_EAGER_MATRIX_CALL_TAC "verify_internal_87_matrix_call"
    0x13fd0 (layout "mldsa87_polyvec_matrix_expand_eager")
    MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
