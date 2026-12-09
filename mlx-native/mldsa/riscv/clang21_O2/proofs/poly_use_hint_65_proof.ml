(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_65_spec.ml";;

let MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
    RISCV_IMAGE_SUBROUTINE_TAC MLDSA_USE_HINT32_FULL
      (mldsa_clang21_O2_image_code (layout "mldsa65_poly_use_hint") 156 rv32_mldsa_use_hint32_mc));;
