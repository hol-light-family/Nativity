(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The API functions of mldsa-native in the clang 21 -O2 image for RV32IM,   *)
(* with their SAFE theorems free of the hypotheses that the rejection        *)
(* samplers terminate. Here, for each API function other than                *)
(* prepare_domain_separation_prefix and each parameter set,                  *)
(* ..._IMAGE_SUBROUTINE_SAFE_FIPS204 is its SAFE theorem with these          *)
(* hypotheses discharged by MLD_FIPS204_DISCHARGE, which rewrites them to    *)
(* true for all inputs (mldsa/lib/mldsa_native_fips204_terminates.ml), as    *)
(* fips204_safe.ml of the AArch64 build does. It assumes only the contracts  *)
(* that the SAFE theorem assumes, and no bound on the secret key: the SAFE   *)
(* theorems of the signing functions hold for all secret keys. The exception *)
(* is prepare_domain_separation_prefix, which samples nothing: it has no     *)
(* ..._SAFE_FIPS204 or ..._FIPS204 theorem.                                  *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_internal_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_internal_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_extmu_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_internal_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_shake256_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_internal_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_internal_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_extmu_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_internal_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_shake256_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_internal_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/keypair_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_internal_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_extmu_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_internal_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_shake256_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_87_spec.ml";;
needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-44.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS204 =
  MLD_FIPS204_DISCHARGE
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;
