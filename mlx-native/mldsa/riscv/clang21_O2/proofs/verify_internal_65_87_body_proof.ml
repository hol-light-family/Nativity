(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_body_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_BODY  =
  mldsa_verify_internal_large_body 6 5 55 49 48 524092 0xf5a4 0xf948 0xfacc 576
    mldsa_verify65_ok mldsa_verify65_mu MLDSA_VERIFY65_RESULT
    MLDSA_VERIFY_INTERNAL_65_MESSAGE_MU MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU
    MLDSA_VERIFY_INTERNAL_65_AFTER_MU MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN;;

let MLDSA_VERIFY_INTERNAL_87_BODY  =
  mldsa_verify_internal_large_body 8 7 75 60 64 524168 0x13eb0 0x14254 0x143d4 560
    mldsa_verify87_ok mldsa_verify87_mu MLDSA_VERIFY87_RESULT
    MLDSA_VERIFY_INTERNAL_87_MESSAGE_MU MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU
    MLDSA_VERIFY_INTERNAL_87_AFTER_MU MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN;;
