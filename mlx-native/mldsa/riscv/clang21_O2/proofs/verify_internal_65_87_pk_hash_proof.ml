(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_pk_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_HASH_PK  =
  mldsa_verify_internal_hash_pk "verify_internal_65_pk_hash"
    0xf5a4 0xf65c 0x8020 1952 14 31 0xf634;;

let MLDSA_VERIFY_INTERNAL_87_HASH_PK  =
  mldsa_verify_internal_hash_pk "verify_internal_87_pk_hash"
    0x13eb0 0x13f6c 0x108e0 2592 15 32 0x13f44;;
