(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_lanes.ml";;

let MLDSA65_ETA_REFILL_LANE_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 65 4 0 0xc9c8 0xc9fc 0xca54 0xca74
  MLDSA65_ETA_REFILL_PASS_0);;

let MLDSA65_ETA_REFILL_LANE_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 65 4 1 0xca74 0xca80 0xcad4 0xcad4
  MLDSA65_ETA_REFILL_PASS_1);;

let MLDSA65_ETA_REFILL_LANE_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 65 4 2 0xcad4 0xcae0 0xcb34 0xcb34
  MLDSA65_ETA_REFILL_PASS_2);;

let MLDSA65_ETA_REFILL_LANE_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 65 4 3 0xcb34 0xcb44 0xcb98 0xcb98
  MLDSA65_ETA_REFILL_PASS_3);;
