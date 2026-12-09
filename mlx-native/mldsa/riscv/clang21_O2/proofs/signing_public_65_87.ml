(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_public_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/prepare_domain_separation_prefix_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/prepare_domain_separation_prefix_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_87_spec.ml";;

let mldsa65_signing_from_stages =
  mldsa_signing_from_stages MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_STAGES;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa65_signing_from_stages MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa65_signing_from_stages MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa65_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa65_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let mldsa87_signing_from_stages =
  mldsa_signing_from_stages MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_STAGES;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa87_signing_from_stages MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa87_signing_from_stages MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa87_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa87_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;
