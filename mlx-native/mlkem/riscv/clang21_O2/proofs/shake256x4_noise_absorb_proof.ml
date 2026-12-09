(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_absorb_spec.ml";;

let RV32_SHAKE256_X4_NOISE_ABSORB = rv32_shake256_x4_noise_absorb_rule false;;

let RV32_SHAKE256_X4_NOISE_ABSORB_CORRECT = rv32_shake256_x4_noise_absorb_rule true;;

let RV32_SHAKE256_X4_NOISE_ABSORB_SAFE = prove
 (RV32_SHAKE256_X4_NOISE_ABSORB_SAFE_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    let input = `\j. if j=0 then read(memory :> bytes(d0:int32,33)) (s0:riscvstate)
                    else if j=1 then read(memory :> bytes(d1:int32,33)) s0
                    else if j=2 then read(memory :> bytes(d2:int32,33)) s0
                    else read(memory :> bytes(d3:int32,33)) s0` in
    RISCV_SAFE_OF_FULL_TAC ~witnesses:[`m:num->num`,input] ~rewrites:[ARITH]
      (MATCH_MP (SPEC_ALL RV32_SHAKE256_X4_NOISE_ABSORB) lib)));;
