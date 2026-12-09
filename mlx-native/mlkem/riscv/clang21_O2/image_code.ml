(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_tobytes_spec.ml";;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SEGMENT_CODE,
    MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_CODE =
  MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES "mlkem_poly_tobytes"
    mlkem_native_poly_tobytes_clang21_O2_mc;;
