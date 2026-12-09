(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/polyvec_calls.ml";;
needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/lib/polyvec_transform.ml";;

let RV32_POLYVEC_IMAGE_CALLS_TAC exec callee =
  RV32_POLYVEC_IMAGE_STEPS_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS exec (layout callee);;

let RV32_POLYVEC_TRANSFORM_TAC = RV32_POLYVEC_TRANSFORM_UNROLLED_TAC
  `rv32im_mlkem_multilevel_O2_load1` MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
  MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;
