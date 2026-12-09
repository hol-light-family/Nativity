(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_reject_correct_spec.ml";;

let ENC_DERAND_K2_REJECT_CORRECT = ENC_REJECT_RULE ~functional:true 2 0x9a18
  ENC_DERAND_K2_EXEC ENC_DERAND_K2_GATE_CORRECT;;

let ENC_DERAND_K3_REJECT_CORRECT = ENC_REJECT_RULE ~functional:true 3 0xcd60
  ENC_DERAND_K3_EXEC ENC_DERAND_K3_GATE_CORRECT;;

let ENC_DERAND_K4_REJECT_CORRECT = ENC_REJECT_RULE ~functional:true 4 0x4758
  ENC_DERAND_K4_EXEC ENC_DERAND_K4_GATE_CORRECT;;
