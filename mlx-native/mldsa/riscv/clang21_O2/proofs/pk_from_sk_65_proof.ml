(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_65_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
  mldsa_pk_from_sk_full_tac MLDSA65_PK_FROM_SK_RUN `mld_pk_from_sk_valid 6 5 4 mld_polyeta_unpack_4 128 skb` 46864);;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  mldsa_keypair_public_projection MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT false);;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  mldsa_keypair_public_projection MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT true);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   []
   (Some `\f. \pk sk rho v (mf:int32) pc base ra. f pk sk rho v pc base ra`)
   []
   []
   (MLD_RV32_POST_TAC ALL_TAC []));;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_PK_FROM_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
