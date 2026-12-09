(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_row.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_87_spec.ml";;

let mldsa87_keypair_compute_row  = assuming_proofs (fun () ->
  mldsa_keypair_compute_row 8 7 96 `mld_polyeta_unpack_2`
  0x12f2c (layout "mldsa87_polyvec_matrix_pointwise_montgomery_row_eager")
    (layout "mldsa87_polyeta_unpack")
  MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLDSA_NATIVE_POLYETA_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA87_KEYPAIR_COMPUTE_ROWS = map mldsa87_keypair_compute_row (0--7);;
