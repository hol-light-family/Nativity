(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/randombytes_plt_spec.ml";;
needs "mlkem/riscv/lib/random_wrapper.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;

let MLKEM_RANDOM_WRAPPER_EXEC = rv32_wrapper_exec
  rv32im_mlkem_multilevel_O2_load1 "rv32im_mlkem_multilevel_O2_";;

let RV32_KEYPAIR_INIT_IMAGE_TAC = RV32_RANDOM_INIT_WITH_TAC
  rv32im_mlkem_multilevel_O2_load1 MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
  MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;

let RV32_RANDOM_INTRO_TAC = RV32_RANDOM_INTRO_WITH_TAC RV32_KEYPAIR_INIT_IMAGE_TAC
  MLKEM_NATIVE_CLANG21_O2_GOT_RANDOMBYTES;;
