(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_65_87_spec.ml";;

let MLDSA_SIGN65_REJECT_ORDER  =
  mldsa_sign_wide_reject_order 5 6 524092 261692 55;;

let MLDSA_SIGN65_REACHED_CHECKS  =
  map (mldsa_sign_wide_reached_checks 5 6 524092 261692 55 MLDSA_SIGN65_REJECT_ORDER) (0--18);;

let MLDSA_SIGN87_REJECT_ORDER  =
  mldsa_sign_wide_reject_order 7 8 524168 261768 75;;

let MLDSA_SIGN87_REACHED_CHECKS  =
  map (mldsa_sign_wide_reached_checks 7 8 524168 261768 75 MLDSA_SIGN87_REJECT_ORDER) (0--24);;
