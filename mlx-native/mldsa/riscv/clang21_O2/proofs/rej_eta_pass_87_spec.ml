(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

let MLDSA87_ETA_INITIAL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10bc8 0x10c44 136 0
  "S1" "A4" "A3" "A5" "S8" (el 0 MLDSA87_ETA_INITIAL_BYTES));;

let MLDSA87_ETA_INITIAL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10c68 0x10ce4 136 160
  "A0" "A5" "A4" "A6" "S9" (el 1 MLDSA87_ETA_INITIAL_BYTES));;

let MLDSA87_ETA_INITIAL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10d04 0x10d80 136 320
  "A0" "A5" "A4" "A6" "S10" (el 2 MLDSA87_ETA_INITIAL_BYTES));;

let MLDSA87_ETA_INITIAL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10da0 0x10e1c 136 480
  "A0" "A5" "A4" "A6" "S11" (el 3 MLDSA87_ETA_INITIAL_BYTES));;

let MLDSA87_ETA_REFILL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10ec8 0x10f68 136 0
  "T1" "A0" "S1" "A1" "S8" (el 0 MLDSA87_ETA_REFILL_BYTES));;

let MLDSA87_ETA_REFILL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10f74 0x10ff0 136 0
  "A6" "A0" "S1" "A1" "S9" (el 1 MLDSA87_ETA_REFILL_BYTES));;

let MLDSA87_ETA_REFILL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x10ffc 0x11078 136 0
  "A7" "A0" "S1" "A1" "S10" (el 2 MLDSA87_ETA_REFILL_BYTES));;

let MLDSA87_ETA_REFILL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x11088 0x11104 136 0
  "T0" "A0" "S1" "A1" "S11" (el 3 MLDSA87_ETA_REFILL_BYTES));;
