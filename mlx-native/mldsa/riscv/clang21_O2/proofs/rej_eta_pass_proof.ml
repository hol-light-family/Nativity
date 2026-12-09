(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

let MLDSA44_ETA_INITIAL_PASS_0  =
  mldsa_rv32_eta_pass 2 0x80bc 0x8138 136 0 "S1" "A4" "A3" "A5" "S8" (el 0 MLDSA44_ETA_INITIAL_BYTES);;
