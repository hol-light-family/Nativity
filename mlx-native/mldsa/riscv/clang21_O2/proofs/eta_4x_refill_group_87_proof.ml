(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_group_87_spec.ml";;

let MLDSA87_ETA_4X_REFILL_PASSES  =
  mldsa_rv32_eta_refill_group 87 2 0x10e94 0x11104
  [MLDSA87_ETA_REFILL_LANE_0;MLDSA87_ETA_REFILL_LANE_1;MLDSA87_ETA_REFILL_LANE_2;MLDSA87_ETA_REFILL_LANE_3];;
