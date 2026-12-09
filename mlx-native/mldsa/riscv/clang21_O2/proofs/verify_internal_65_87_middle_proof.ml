(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_middle_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_MIDDLE  =
  mldsa_verify_internal_large_middle 6 5 55 49 48 0xf6b0 0xf800 0xf948
    MLDSA_VERIFY_INTERNAL_65_TO_ROWS MLDSA_VERIFY_INTERNAL_65_ROWS;;

let MLDSA_VERIFY_INTERNAL_87_MIDDLE  =
  mldsa_verify_internal_large_middle 8 7 75 60 64 0x13fbc 0x1410c 0x14254
    MLDSA_VERIFY_INTERNAL_87_TO_ROWS MLDSA_VERIFY_INTERNAL_87_ROWS;;
