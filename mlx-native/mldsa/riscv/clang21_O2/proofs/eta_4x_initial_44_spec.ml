(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_initial_passes.ml";;

let MLDSA44_ETA_4X_INITIAL_PASSES  = assuming_proofs (fun () ->
  mldsa_rv32_eta_initial_passes 44 2 0x80a4 0x8310
  [MLDSA44_ETA_INITIAL_PASS_0;MLDSA44_ETA_INITIAL_PASS_1;MLDSA44_ETA_INITIAL_PASS_2;MLDSA44_ETA_INITIAL_PASS_3]);;
