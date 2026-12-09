(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rejection_44_spec.ml";;

let MLDSA44_ETA_4X_REJECTION  =
  mldsa_rv32_eta_rejection 44 2 0x80a4 0x861c
  MLDSA44_ETA_4X_INITIAL_PASSES MLDSA44_ETA_4X_INITIAL_DISPATCH MLDSA44_ETA_4X_REFILL_LOOP;;
