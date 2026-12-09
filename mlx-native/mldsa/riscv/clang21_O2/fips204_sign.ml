(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The signing functions of mldsa-native in the clang 21 -O2 image for       *)
(* RV32IM, stated with the FIPS 204 specification of ML-DSA in               *)
(* spec/fips204/fips204.ml: for each of signature_internal, signature,       *)
(* signature_extmu, signature_pre_hash_internal and                          *)
(* signature_pre_hash_shake256 and each parameter set, the theorem           *)
(* ..._FIPS204 states the result and the signature with FIPS 204's           *)
(* ML-DSA.Sign (mldsa_sign and its variants), for secret keys whose packed   *)
(* s2 fields are at most 2 * eta, as the AArch64 theorems do; every key made *)
(* by key generation is such a key. The theorems are proved by the jobs      *)
(* proofs/signing_fips204_NN_proof.ml, in the import form from the proofs of *)
(* the signing loop stated with FIPS 204 (proofs/signing_public_full_NN.ml)  *)
(* and of the challenge sampler poly_challenge, then restated in the form of *)
(* the AArch64 build (mldsa/riscv/lib/api_restate.ml); here they are bound   *)
(* at the top level, where the link closes them.                             *)
(* ========================================================================= *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_87_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-44.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;
