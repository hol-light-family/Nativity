(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_row.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_65_spec.ml";;

let mldsa65_keypair_compute_row  = assuming_proofs (fun () ->
  mldsa_keypair_compute_row 6 5 128 `mld_polyeta_unpack_4`
  0xe5e0 (layout "mldsa65_polyvec_matrix_pointwise_montgomery_row_eager")
    (layout "mldsa65_polyeta_unpack")
  MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA65_KEYPAIR_COMPUTE_ROWS = map mldsa65_keypair_compute_row (0--5);;
