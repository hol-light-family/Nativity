(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_shake_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_group_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_dispatch_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_iteration.ml";;

let MLDSA44_ETA_4X_REFILL_ITERATION  = assuming_proofs (fun () ->
  mldsa_rv32_eta_iteration 44 2 0x8354 0x861c
  MLDSA44_ETA_4X_REFILL_SHAKE MLDSA44_ETA_4X_REFILL_PASSES MLDSA44_ETA_4X_REFILL_DISPATCH);;
