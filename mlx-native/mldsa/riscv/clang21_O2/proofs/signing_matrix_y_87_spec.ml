(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_87_spec.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_matrix_y 8 7
    (layout "mldsa87_polyvec_matrix_pointwise_montgomery_yvec_eager")
    (layout "mldsa87_polyvecl_ntt") (layout "mldsa87_polyvecl_pointwise_acc_montgomery")
    (layout "mldsa87_polyveck_invntt_tomont")
    [0x1284c;0x12858;0x1286c;0x12880;0x1289c;0x128b8;0x128d4;0x128f8;0x12918;0x12934;0x12960]
    MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
