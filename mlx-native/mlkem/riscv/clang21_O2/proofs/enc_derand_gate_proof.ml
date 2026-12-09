(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_gate_spec.ml";;

let ENC_DERAND_K2_GATE = ENC_DERAND_K2_GATE_PROOF ();;

let ENC_DERAND_K3_GATE = ENC_DERAND_K3_GATE_PROOF ();;

let ENC_DERAND_K4_GATE = ENC_DERAND_K4_GATE_PROOF ();;
