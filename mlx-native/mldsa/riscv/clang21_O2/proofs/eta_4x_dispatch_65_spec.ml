(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_dispatch.ml";;

let MLDSA65_ETA_4X_INITIAL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 65 true 0xc954 0xc9a0 0xcbbc);;

let MLDSA65_ETA_4X_REFILL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_eta_dispatch 65 false 0xcb98 0xc9a0 0xcbbc);;
