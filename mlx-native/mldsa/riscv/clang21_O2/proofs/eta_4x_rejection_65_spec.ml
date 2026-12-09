(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_initial_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_loop_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rejection.ml";;

let MLDSA65_ETA_4X_REJECTION  = assuming_proofs (fun () ->
  mldsa_rv32_eta_rejection 65 4 0xc774 0xcbbc
  MLDSA65_ETA_4X_INITIAL_PASSES MLDSA65_ETA_4X_INITIAL_DISPATCH MLDSA65_ETA_4X_REFILL_LOOP);;
