(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_87_spec.ml";;

let MLDSA_NATIVE_POLYZ_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYZ_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RISCV_IMAGE_SUBROUTINE_TAC MLDSA_POLYZ20_SUBROUTINE_FULL
    (rv32_mldsa_polyz_unpack_image_code rv32im_mldsa_multilevel_O2_image
      rv32im_mldsa_multilevel_O2_load1 0x4440 (layout "mldsa87_polyz_unpack")
       rv32_mldsa_polyz20_mc));;
