(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_lanes.ml";;

let MLDSA87_ETA_REFILL_LANE_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 87 2 0 0x10e94 0x10ec8 0x10f48 0x10f68
  MLDSA87_ETA_REFILL_PASS_0);;

let MLDSA87_ETA_REFILL_LANE_1  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 87 2 1 0x10f68 0x10f74 0x10ff0 0x10ff0
  MLDSA87_ETA_REFILL_PASS_1);;

let MLDSA87_ETA_REFILL_LANE_2  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 87 2 2 0x10ff0 0x10ffc 0x11078 0x11078
  MLDSA87_ETA_REFILL_PASS_2);;

let MLDSA87_ETA_REFILL_LANE_3  = assuming_proofs (fun () ->
  mldsa_rv32_eta_optional_lane 87 2 3 0x11078 0x11088 0x11104 0x11104
  MLDSA87_ETA_REFILL_PASS_3);;
