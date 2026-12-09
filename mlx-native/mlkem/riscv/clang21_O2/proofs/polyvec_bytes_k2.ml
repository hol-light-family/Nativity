(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/polyvec_bytes.ml";;

let MLKEM_VEC2_BYTES_INIT_TAC = MLKEM_VEC_BYTES_INIT_TAC
  `rv32im_mlkem_multilevel_O2_load1` MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;;
