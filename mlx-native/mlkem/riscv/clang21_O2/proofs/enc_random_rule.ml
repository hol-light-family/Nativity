(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_random_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_safety_contracts.ml";;
needs "mlkem/riscv/lib/enc_random_inline.ml";;

let rv32_enc_random_events = rv32_inline_enc_events_definition
  "rv32_enc_random_events" `plt_randombytes:num`;;

let MLKEM_RANDOM_ENC_RULE ?(safe=false) variant stmt =
  let contract = if safe then rv32_enc_derand_safe_contract else rv32_enc_derand_full_contract in
  rv32_inline_enc_rule MLKEM_RANDOM_WRAPPER_EXEC RV32_RANDOM_INTRO_TAC
    MLKEM_NATIVE_CLANG21_O2_IMAGE_READS MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE
    contract rv32_enc_random_events safe variant stmt;;
