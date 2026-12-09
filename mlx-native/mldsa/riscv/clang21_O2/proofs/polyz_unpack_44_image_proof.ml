(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_44_image_spec.ml";;

let MLDSA_NATIVE_POLYZ_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYZ_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RISCV_IMAGE_SUBROUTINE_TAC MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL
    (rv32_mldsa_polyz44_image_code rv32im_mldsa_multilevel_O2_image
       rv32im_mldsa_multilevel_O2_load1 0x4440 (layout "mldsa44_polyz_unpack")
       rv32im_mldsa_multilevel_O2_mldsa44_polyz_unpack_mc));;
