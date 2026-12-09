(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_after_mu_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_AFTER_MU  =
  mldsa_verify_internal_after_mu 6 5 55 49 48 0xf6b0 0xfacc
    MLDSA_VERIFY_INTERNAL_65_MIDDLE MLDSA_VERIFY_INTERNAL_65_HASH_AND_ABI_RETURN MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN;;

let MLDSA_VERIFY_INTERNAL_87_AFTER_MU  =
  mldsa_verify_internal_after_mu 8 7 75 60 64 0x13fbc 0x143d4
    MLDSA_VERIFY_INTERNAL_87_MIDDLE MLDSA_VERIFY_INTERNAL_87_HASH_AND_ABI_RETURN MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN;;
