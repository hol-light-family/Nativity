(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_65_spec.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_matrix_y 6 5
    (layout "mldsa65_polyvec_matrix_pointwise_montgomery_yvec_eager")
    (layout "mldsa65_polyvecl_ntt") (layout "mldsa65_polyvecl_pointwise_acc_montgomery")
    (layout "mldsa65_polyveck_invntt_tomont")
    [0xdfd8;0xdfe4;0xdff8;0xe00c;0xe028;0xe044;0xe060;0xe07c;0xe0a8]
    MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
