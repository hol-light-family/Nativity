(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_spec.ml";;

let RV32_DECOMPRESS_FULL_TAC = RV32_DECOMPRESS_IMAGE_FULL_TAC `rv32im_mlkem_multilevel_O2_load1`
  MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;;
