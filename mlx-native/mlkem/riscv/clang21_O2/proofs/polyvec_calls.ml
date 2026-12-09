(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/polyvec_bytes_k2.ml";;
needs "mlkem/riscv/lib/polyvec_calls.ml";;

let RV32_POLYVEC_REDUCE_TAC = RV32_POLYVEC_REDUCE_UNROLLED_TAC
  `rv32im_mlkem_multilevel_O2_load1` MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;;
