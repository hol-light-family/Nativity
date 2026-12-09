(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/keccak_x4_bytes.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "lib/riscv/event_bounds.ml";;

let RV32_REJ_EXTRACT4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_keccakf1600x4_extract_bytes";;

let rv32_rej_extract_loop_rule = assuming_proofs (fun () ->
  rv32_keccak_x4_extract_loop_rule `rv32im_mlkem_multilevel_O2_load1` RV32_REJ_EXTRACT4_EXEC);;

let RV32_REJ_EXTRACT4_LOOPS = map rv32_rej_extract_loop_rule
 [0x6a64,`A7`,`A1`,`T0`,`T1`;0x6a84,`A1`,`A2`,`A5`,`A7`;
  0x6aa0,`A1`,`A3`,`A2`,`A5`;0x6abc,`A0`,`A4`,`A6`,`A1`];;
