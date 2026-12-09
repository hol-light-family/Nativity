(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_initial_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_loop_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rejection.ml";;

let MLDSA87_ETA_4X_REJECTION  = assuming_proofs (fun () ->
  mldsa_rv32_eta_rejection 87 2 0x10bb0 0x11128
  MLDSA87_ETA_4X_INITIAL_PASSES MLDSA87_ETA_4X_INITIAL_DISPATCH MLDSA87_ETA_4X_REFILL_LOOP);;
