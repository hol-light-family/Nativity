(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_shake_44_spec.ml";;

let MLDSA44_ETA_4X_REFILL_SHAKE  =
  mldsa_rv32_eta_refill_shake 44 0x8354 0x8388;;
