(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_ROW_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_matrix_row_with_stack 87 8 7 48
    (layout "mldsa87_polyvec_matrix_pointwise_montgomery_row_eager")
    (layout "mldsa87_polyvecl_pointwise_acc_montgomery")
    MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
