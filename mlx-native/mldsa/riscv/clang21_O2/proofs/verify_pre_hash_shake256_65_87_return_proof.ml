(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_return_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_RETURN  =
  verify_shake256_return verify_shake256_65;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_RETURN  =
  verify_shake256_return verify_shake256_87;;
