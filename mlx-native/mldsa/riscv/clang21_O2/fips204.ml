(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The functions keypair_internal, keypair and pk_from_sk of mldsa-native in *)
(* the clang 21 -O2 image for RV32IM, stated with the FIPS 204 specification *)
(* of ML-DSA in spec/fips204/fips204.ml: for each of them and each parameter *)
(* set, the theorem ..._FIPS204 is its CORRECT theorem with the inputs and   *)
(* outputs as byte strings and the results those of the FIPS 204 functions,  *)
(* for all seeds and keys, the hypotheses that the rejection samplers        *)
(* terminate discharged by MLD_FIPS204_DISCHARGE. The theorems are proved by *)
(* jobs of the link (proofs/fips204_keys_NN_proof.ml and                     *)
(* proofs/fips204_pk_from_sk_NN_proof.ml), in the import form from the       *)
(* CORRECT theorems and the lemmas of mldsa/lib/mldsa_native_fips204_*.ml,   *)
(* then restated in the form of the AArch64 build                            *)
(* (mldsa/riscv/lib/api_restate.ml); here they are bound at the top level,   *)
(* where the link closes them. The signing and verification functions are in *)
(* fips204_sign.ml and fips204_verify.ml.                                    *)
(* ========================================================================= *)

needs "mldsa/riscv/clang21_O2/proofs/fips204_keys_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/fips204_pk_from_sk_44_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/fips204_keys_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/fips204_pk_from_sk_65_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/fips204_keys_87_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/fips204_pk_from_sk_87_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-44.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;

let MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  MLDSA_NATIVE_PK_FROM_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204;;
