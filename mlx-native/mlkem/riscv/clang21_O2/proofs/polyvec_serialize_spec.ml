(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_calls.ml";;
needs "mlkem/riscv/lib/polyvec_serialize.ml";;

let RV32_POLYVEC_FROMBYTES_TAC =
  RV32_POLYVEC_FROMBYTES_UNROLLED_TAC (fun full trace -> MLKEM_VEC2_BYTES_INIT_TAC full trace);;

let RV32_POLYVEC_TOBYTES_TAC = assuming_proofs (fun () ->
  RV32_POLYVEC_TOBYTES_UNROLLED_TAC (fun full trace -> MLKEM_VEC2_BYTES_INIT_TAC full trace));;
