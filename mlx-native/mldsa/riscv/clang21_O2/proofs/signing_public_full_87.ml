(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_public_from_core.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_87_spec.ml";;

(* Relative to the concrete response and challenge at this level. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_RESPONSE_AND_CHALLENGE =
  PURE_REWRITE_RULE[rv32_mldsa87_core_full] MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_RESPONSE_AND_CHALLENGE;;

let mldsa87_public_from_response_and_challenge wrapper =
  let full=MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_RESPONSE_AND_CHALLENGE in let pending=lhand(concl full) in
  DISCH pending (mldsa_signing_public_from_core 112000 (MP full (ASSUME pending)) wrapper);;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_RESPONSE_AND_CHALLENGE =
  mldsa87_public_from_response_and_challenge MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_RESPONSE_AND_CHALLENGE =
  mldsa87_public_from_response_and_challenge MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_RESPONSE_AND_CHALLENGE =
  mldsa87_public_from_response_and_challenge MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_RESPONSE_AND_CHALLENGE =
  mldsa87_public_from_response_and_challenge MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;
