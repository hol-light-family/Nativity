(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_matrix_row_with_stack 65 6 5 16
    (layout "mldsa65_polyvec_matrix_pointwise_montgomery_row_eager")
    (layout "mldsa65_polyvecl_pointwise_acc_montgomery")
    MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
