(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_HASH_FINALIZE  =
  mldsa_verify_internal_hash_finalize "verify_internal_65_hash_finalize"
    0xf800 0xf87c 0x98a0 0x98e0 0x9be0 768;;

let MLDSA_VERIFY_INTERNAL_87_HASH_FINALIZE  =
  mldsa_verify_internal_hash_finalize "verify_internal_87_hash_finalize"
    0x1410c 0x14188 0x108a0 0x108e0 0x10ce0 1024;;
