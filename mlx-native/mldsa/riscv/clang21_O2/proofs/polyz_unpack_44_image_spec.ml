(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_44_spec.ml";;

needs "mldsa/riscv/lib/polyz_unpack_44_image.ml";;

needs "mldsa/riscv/clang21_O2/libmldsa.ml";;

needs "lib/riscv/image_lift.ml";;

let MLDSA_NATIVE_POLYZ_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_mldsa_polyz44_image_statement
    `rv32im_mldsa_multilevel_O2_image` (layout "mldsa44_polyz_unpack") 0x16f4c;;

let MLDSA_NATIVE_POLYZ_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYZ_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
