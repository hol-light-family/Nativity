(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_iteration_65_spec.ml";;

let MLDSA65_ETA_4X_REFILL_ITERATION  =
  mldsa_rv32_eta_iteration 65 4 0xc9a0 0xcbbc
  MLDSA65_ETA_4X_REFILL_SHAKE MLDSA65_ETA_4X_REFILL_PASSES MLDSA65_ETA_4X_REFILL_DISPATCH;;
