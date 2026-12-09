(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_lanes_44_spec.ml";;

let MLDSA44_ETA_REFILL_LANE_0  =
  mldsa_rv32_eta_optional_lane 44 2 0 0x8388 0x83bc 0x843c 0x845c
  MLDSA44_ETA_REFILL_PASS_0;;

let MLDSA44_ETA_REFILL_LANE_1  =
  mldsa_rv32_eta_optional_lane 44 2 1 0x845c 0x8468 0x84e4 0x84e4
  MLDSA44_ETA_REFILL_PASS_1;;

let MLDSA44_ETA_REFILL_LANE_2  =
  mldsa_rv32_eta_optional_lane 44 2 2 0x84e4 0x84f0 0x856c 0x856c
  MLDSA44_ETA_REFILL_PASS_2;;

let MLDSA44_ETA_REFILL_LANE_3  =
  mldsa_rv32_eta_optional_lane 44 2 3 0x856c 0x857c 0x85f8 0x85f8
  MLDSA44_ETA_REFILL_PASS_3;;
