(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_core_call_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CORE_CALL  =
  verify_shake256_core_call verify_shake256_65
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_PREFIX
    MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CORE_CALL  =
  verify_shake256_core_call verify_shake256_87
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_PREFIX
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;
