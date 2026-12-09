(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_shake.ml";;

let MLDSA65_ETA_4X_REFILL_SHAKE  = assuming_proofs (fun () ->
  mldsa_rv32_eta_refill_shake 65 0xc9a0 0xc9c8);;
