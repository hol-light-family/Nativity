(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_gate_correct_spec.ml";;

let ENC_DERAND_K2_GATE_CORRECT = ENC_DERAND_K2_GATE_CORRECT_PROOF ();;

let ENC_DERAND_K3_GATE_CORRECT = ENC_DERAND_K3_GATE_CORRECT_PROOF ();;

let ENC_DERAND_K4_GATE_CORRECT = ENC_DERAND_K4_GATE_CORRECT_PROOF ();;
