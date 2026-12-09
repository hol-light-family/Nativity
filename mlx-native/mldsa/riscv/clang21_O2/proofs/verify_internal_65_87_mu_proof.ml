(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_mu_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_MESSAGE_MU  =
  mldsa_verify_internal_message_mu "verify_internal_65_message_mu"
    0xf5a4 0xf6b0 0x8020 0x98a0 1952 576
    MLDSA_VERIFY_INTERNAL_65_HASH_PK MLDSA_VERIFY_INTERNAL_65_HASH_MU;;

let MLDSA_VERIFY_INTERNAL_87_MESSAGE_MU  =
  mldsa_verify_internal_message_mu "verify_internal_87_message_mu"
    0x13eb0 0x13fbc 0x108e0 0x108a0 2592 560
    MLDSA_VERIFY_INTERNAL_87_HASH_PK MLDSA_VERIFY_INTERNAL_87_HASH_MU;;
