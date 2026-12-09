(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_dispatch.ml";;

let MLDSA87_ETA_4X_INITIAL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 87 true 0x10e1c 0x10e60 0x11128);;

let MLDSA87_ETA_4X_REFILL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 87 false 0x11104 0x10e60 0x11128);;
