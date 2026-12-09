(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_compare_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE_COMPARE  =
  mldsa_verify_internal_challenge_compare 0xf8dc 0xf948 48 0x9860 0x9820;;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE_COMPARE  =
  mldsa_verify_internal_challenge_compare 0x141e8 0x14254 64 0x10860 0x10820;;
