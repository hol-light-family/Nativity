(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_dispatch_spec.ml";;

let MLDSA_UNIFORM_4X_INITIAL_DISPATCH  =
  mldsa_rv32_uniform_dispatch true;;

let MLDSA_UNIFORM_4X_REFILL_DISPATCH  =
  mldsa_rv32_uniform_dispatch false;;
