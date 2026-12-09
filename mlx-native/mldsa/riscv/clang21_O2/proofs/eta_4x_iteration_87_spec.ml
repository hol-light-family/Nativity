(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_shake_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_group_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_dispatch_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_iteration.ml";;

let MLDSA87_ETA_4X_REFILL_ITERATION  = assuming_proofs (fun () ->
  mldsa_rv32_eta_iteration 87 2 0x10e60 0x11128
  MLDSA87_ETA_4X_REFILL_SHAKE MLDSA87_ETA_4X_REFILL_PASSES MLDSA87_ETA_4X_REFILL_DISPATCH);;
