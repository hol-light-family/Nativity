(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_pack_row_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_PACK_ROW  =
  mldsa_verify_internal_pack_row 6 0xf7d4 0xf720 (layout "mldsa65_poly_use_hint")
    MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_PACK_ROW  =
  mldsa_verify_internal_pack_row 8 0x140e0 0x1402c (layout "mldsa87_poly_use_hint")
    MLDSA_NATIVE_POLY_USE_HINT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
