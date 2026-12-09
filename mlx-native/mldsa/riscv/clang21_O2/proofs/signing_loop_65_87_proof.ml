(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_65_87_spec.ml";;

let MLDSA_SIGN65_DECISION  =
  mldsa_sign_wide_decision 5 0xef4c MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION;;

let MLDSA_SIGN87_DECISION  =
  mldsa_sign_wide_decision 7 0x13870 MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_BOUNDED_LOOP  =
  mldsa_sign_wide_bounded_loop 5 MLDSA_SIGN65_DECISION;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_BOUNDED_LOOP  =
  mldsa_sign_wide_bounded_loop 7 MLDSA_SIGN87_DECISION;;
