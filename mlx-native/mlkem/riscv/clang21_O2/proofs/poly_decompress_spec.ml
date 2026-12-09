(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/poly_decompress.ml";;

let rv32_decompress_loop_stmt = rv32_decompress_image_loop_stmt `rv32im_mlkem_multilevel_O2_load1`;;
let RV32_DECOMPRESS_FULL_TAC = assuming_proofs (fun () -> RV32_DECOMPRESS_IMAGE_FULL_TAC `rv32im_mlkem_multilevel_O2_load1`
  MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED);;
