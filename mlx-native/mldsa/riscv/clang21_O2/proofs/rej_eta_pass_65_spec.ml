(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

let MLDSA65_ETA_INITIAL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xc790 0xc7e4 272 0
  "S1" "A5" "A4" "A6" "S8" (el 0 MLDSA65_ETA_INITIAL_BYTES));;

let MLDSA65_ETA_INITIAL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xc810 0xc864 272 288
  "A0" "A6" "A5" "A7" "S9" (el 1 MLDSA65_ETA_INITIAL_BYTES));;

let MLDSA65_ETA_INITIAL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xc888 0xc8dc 272 576
  "A0" "A6" "A5" "A7" "S10" (el 2 MLDSA65_ETA_INITIAL_BYTES));;

let MLDSA65_ETA_INITIAL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xc900 0xc954 272 864
  "A0" "A6" "A5" "A7" "S11" (el 3 MLDSA65_ETA_INITIAL_BYTES));;

let MLDSA65_ETA_REFILL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xc9fc 0xca74 136 0
  "T1" "A0" "S2" "A1" "S8" (el 0 MLDSA65_ETA_REFILL_BYTES));;

let MLDSA65_ETA_REFILL_PASS_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xca80 0xcad4 136 0
  "A6" "A0" "S2" "A1" "S9" (el 1 MLDSA65_ETA_REFILL_BYTES));;

let MLDSA65_ETA_REFILL_PASS_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xcae0 0xcb34 136 0
  "A7" "A0" "S2" "A1" "S10" (el 2 MLDSA65_ETA_REFILL_BYTES));;

let MLDSA65_ETA_REFILL_PASS_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 4 0xcb44 0xcb98 136 0
  "A3" "A0" "S2" "A1" "S11" (el 3 MLDSA65_ETA_REFILL_BYTES));;
