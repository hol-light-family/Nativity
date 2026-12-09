(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_65_spec.ml";;

let MLDSA_NATIVE_POLYZ_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYZ_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RISCV_IMAGE_SUBROUTINE_TAC MLDSA_POLYZ20_SUBROUTINE_FULL
    (mldsa_clang21_O2_image_code (layout "mldsa65_polyz_unpack") 128 rv32_mldsa_polyz20_mc));;
