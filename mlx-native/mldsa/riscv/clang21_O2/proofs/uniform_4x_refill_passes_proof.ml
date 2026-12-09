(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_refill_passes_spec.ml";;

let MLDSA_UNIFORM_4X_REFILL_LANE_0  =
  mldsa_rv32_uniform_refill_lane 0 0x7680 0x76a4 0x7700 `S10` MLDSA_UNIFORM_4X_REFILL_BUFFER_0;;

let MLDSA_UNIFORM_4X_REFILL_LANE_1  =
  mldsa_rv32_uniform_refill_lane 1 0x7700 0x7710 0x7754 `S11` MLDSA_UNIFORM_4X_REFILL_BUFFER_1;;

let MLDSA_UNIFORM_4X_REFILL_LANE_2  =
  mldsa_rv32_uniform_refill_lane 2 0x7754 0x7764 0x77a8 `S6` MLDSA_UNIFORM_4X_REFILL_BUFFER_2;;

let MLDSA_UNIFORM_4X_REFILL_LANE_3  =
  mldsa_rv32_uniform_refill_lane 3 0x77a8 0x77c4 0x7810 `S7` MLDSA_UNIFORM_4X_REFILL_BUFFER_3;;
