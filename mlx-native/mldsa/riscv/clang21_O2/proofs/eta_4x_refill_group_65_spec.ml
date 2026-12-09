(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_lanes_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_group.ml";;

let MLDSA65_ETA_4X_REFILL_PASSES  = assuming_proofs (fun () ->
  mldsa_rv32_eta_refill_group 65 4 0xc9c8 0xcb98
  [MLDSA65_ETA_REFILL_LANE_0;MLDSA65_ETA_REFILL_LANE_1;MLDSA65_ETA_REFILL_LANE_2;MLDSA65_ETA_REFILL_LANE_3]);;
