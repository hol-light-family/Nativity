(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_dispatch.ml";;

let MLDSA44_ETA_4X_INITIAL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 44 true 0x8310 0x8354 0x861c);;

let MLDSA44_ETA_4X_REFILL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 44 false 0x85f8 0x8354 0x861c);;
