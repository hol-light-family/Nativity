(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_hash_abi_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_HASH_AND_ABI_RETURN  =
  mldsa_verify_internal_hash_abi "verify_internal_65_hash_abi" 0xf800 0xfacc 0x9820 768 48
    MLDSA_VERIFY_INTERNAL_65_HASH_FINALIZE MLDSA_VERIFY_INTERNAL_65_SQUEEZE_CLEAR
    MLDSA_VERIFY_INTERNAL_65_CHALLENGE_COMPARE MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN;;

let MLDSA_VERIFY_INTERNAL_87_HASH_AND_ABI_RETURN  =
  mldsa_verify_internal_hash_abi "verify_internal_87_hash_abi" 0x1410c 0x143d4 0x10820 1024 64
    MLDSA_VERIFY_INTERNAL_87_HASH_FINALIZE MLDSA_VERIFY_INTERNAL_87_SQUEEZE_CLEAR
    MLDSA_VERIFY_INTERNAL_87_CHALLENGE_COMPARE MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN;;
