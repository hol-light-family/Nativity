(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/keccak_x4_bytes.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "lib/riscv/event_bounds.ml";;

let RV32_REJ_XOR4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_keccakf1600x4_xor_bytes";;

let rv32_rej_xor_loop_rule = assuming_proofs (fun () ->
  rv32_keccak_x4_xor_loop_rule `rv32im_mlkem_multilevel_O2_load1` RV32_REJ_XOR4_EXEC);;

let RV32_REJ_XOR4_LOOPS = map rv32_rej_xor_loop_rule
 [0x6ae4,`A7`,`A1`,`T0`,`T1`,`T2`;0x6b0c,`A1`,`A2`,`A7`,`T0`,`T1`;
  0x6b34,`A1`,`A3`,`A2`,`A7`,`T0`;0x6b5c,`A5`,`A4`,`A6`,`A0`,`A1`];;
