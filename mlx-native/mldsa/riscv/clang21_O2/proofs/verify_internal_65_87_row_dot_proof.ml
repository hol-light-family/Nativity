(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_dot_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_ROW_DOT  =
  mldsa_verify_internal_row_dot 65 6 5 16 0xf720 0xf744
    (layout "mldsa65_polyvec_matrix_pointwise_montgomery_row_eager") 0x8420
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_ROW_DOT  =
  mldsa_verify_internal_row_dot 87 8 7 48 0x1402c 0x14050
    (layout "mldsa87_polyvec_matrix_pointwise_montgomery_row_eager") 0xec20
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
