(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_spec.ml";;

needs "mlkem/riscv/lib/keccak_x4_absorb.ml";;

let RV32_REJ_ABSORB4_CORE_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlk_keccak_absorb_once_x4";;

let rv32_rej_x4_absorb_short_core_rule = assuming_proofs (fun () ->
  rv32_keccak_x4_absorb_short_rule `rv32im_mlkem_multilevel_O2_load1` RV32_REJ_ABSORB4_CORE_EXEC
    RV32_REJ_X4_XOR);;

let RV32_REJ_X4_ABSORB34_CORE = rv32_rej_x4_absorb_short_core_rule 168 34;;
let RV32_SHAKE256_X4_ABSORB33_CORE = rv32_rej_x4_absorb_short_core_rule 136 33;;
