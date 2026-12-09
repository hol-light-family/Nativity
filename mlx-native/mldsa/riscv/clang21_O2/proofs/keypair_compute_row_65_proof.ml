(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_row_65_spec.ml";;

let mldsa65_keypair_compute_row  =
  mldsa_keypair_compute_row 6 5 128 `mld_polyeta_unpack_4`
  0xe5e0 (layout "mldsa65_polyvec_matrix_pointwise_montgomery_row_eager")
    (layout "mldsa65_polyeta_unpack")
  MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
