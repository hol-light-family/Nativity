(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The verification functions of mldsa-native in the clang 21 -O2 image for  *)
(* RV32IM, stated with the FIPS 204 specification of ML-DSA in               *)
(* spec/fips204/fips204.ml: for each of verify_internal, verify,             *)
(* verify_extmu, verify_pre_hash_internal and verify_pre_hash_shake256 and   *)
(* each parameter set, the theorem ..._FIPS204 is its CORRECT theorem with   *)
(* the inputs as byte strings and the result that of FIPS 204's              *)
(* ML-DSA.Verify (mldsa_verify and its variants). The theorems are proved by *)
(* jobs of the link (proofs/verify_44_fips204,                               *)
(* proofs/verify_*_65_87_projections, proofs/verify_public_65_87 and         *)
(* proofs/verify_pre_hash_*_fips204), in the import form from the CORRECT    *)
(* theorems and the lemmas of mldsa/lib/mldsa_native_fips204_verify.ml, then *)
(* restated in the form of the AArch64 build                                 *)
(* (mldsa/riscv/lib/api_restate.ml); here they are bound at the top level,   *)
(* where the link closes them.                                               *)
(* ========================================================================= *)

needs "mldsa/riscv/clang21_O2/proofs/verify_44_fips204_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_fips204_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_fips204_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_projections_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_public_65_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_87_projections_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_65_87_projections_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_fips204_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-44.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;
