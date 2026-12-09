(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_public_from_core.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE =
  REWRITE_RULE[rv32_mldsa44_core_full]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CORE_FROM_CHALLENGE;;

(* Specialize each public entry at the proven workspace depths. Keep
   the intermediate challenge contract and, for the randomized entries, the
   imported randomness contract as explicit antecedents. *)
let mldsa44_public_from_challenge =
  mldsa_signing_public_from_core 49248 MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CORE_FROM_CHALLENGE;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE =
  mldsa44_public_from_challenge MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE =
  mldsa44_public_from_challenge MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE =
  mldsa44_public_from_challenge MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FROM_CHALLENGE =
  mldsa44_public_from_challenge MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;
