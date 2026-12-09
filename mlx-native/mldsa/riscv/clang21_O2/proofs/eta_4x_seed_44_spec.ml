(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_seed_spec.ml";;

let MLDSA44_ETA_4X_SEEDS  = assuming_proofs (fun () ->
  mldsa_rv32_eta_seed4 44 0x7fd8 0x8060);;
