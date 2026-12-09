(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_iteration_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_loop.ml";;

let MLDSA65_ETA_4X_REFILL_LOOP  = assuming_proofs (fun () ->
  mldsa_rv32_eta_refill_loop 4 0xc9a0 0xcbbc MLDSA65_ETA_4X_REFILL_ITERATION);;
