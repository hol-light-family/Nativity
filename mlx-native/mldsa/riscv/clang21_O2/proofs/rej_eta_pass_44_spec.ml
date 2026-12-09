(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

let MLDSA44_ETA_INITIAL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x815c 0x81d8 136 160 "A0" "A5" "A4" "A6" "S9" (el 1 MLDSA44_ETA_INITIAL_BYTES));;

let MLDSA44_ETA_INITIAL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x81f8 0x8274 136 320 "A0" "A5" "A4" "A6" "S10" (el 2 MLDSA44_ETA_INITIAL_BYTES));;

let MLDSA44_ETA_INITIAL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x8294 0x8310 136 480 "A0" "A5" "A4" "A6" "S11" (el 3 MLDSA44_ETA_INITIAL_BYTES));;

let MLDSA44_ETA_REFILL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x83bc 0x845c 136 0 "T1" "A0" "S1" "A1" "S8" (el 0 MLDSA44_ETA_REFILL_BYTES));;

let MLDSA44_ETA_REFILL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x8468 0x84e4 136 0 "A6" "A0" "S1" "A1" "S9" (el 1 MLDSA44_ETA_REFILL_BYTES));;

let MLDSA44_ETA_REFILL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x84f0 0x856c 136 0 "A7" "A0" "S1" "A1" "S10" (el 2 MLDSA44_ETA_REFILL_BYTES));;

let MLDSA44_ETA_REFILL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x857c 0x85f8 136 0 "T0" "A0" "S1" "A1" "S11" (el 3 MLDSA44_ETA_REFILL_BYTES));;
