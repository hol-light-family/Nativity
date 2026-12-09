(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  =
  mldsa_verify_extmu_large_full
    MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    "verify_extmu_65" (layout "mldsa65_verify_extmu")
    (layout "mldsa65_verify_internal") mldsa_verify65_mu
    MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false
    MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true
    MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["muaddr",`mu:int32`;
    "mu",`MU:num`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig mu pk sigb pkb MU (mf:int32) pc base ra. D pc (word_add base
     (word 45248)) ra pk sig mu pkb sigb MU mr`)
   []
   []
   (MLD_RV32_POST_TAC ALL_TAC [mldsa_verify65_ok]));;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
