(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_frame_65_87_spec.ml";;

let MLDSA_SIGN65_DECISION_PRESERVES  =
  mldsa_sign_wide_decision_preserves 6 5 524092 261692 3309;;

let MLDSA_SIGN87_DECISION_PRESERVES  =
  mldsa_sign_wide_decision_preserves 8 7 524168 261768 4627;;

let MLDSA_SIGN65_DECISION_BOUNDS  =
  mldsa_sign_wide_decision_bounds 5 3309 0x10850;;

let MLDSA_SIGN87_DECISION_BOUNDS  =
  mldsa_sign_wide_decision_bounds 7 4627 0x1a160;;
