(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  =
  mldsa_verify_public_full
    MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    "verify_87" (layout "mldsa87_verify") 0x121c0 (layout "mldsa87_verify_internal")
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY87_PURE_MU = prove
 (`!key ctxlen c mlen m mu.
      m < 2 EXP (8 * mlen)
      ==> mldsa_verify87_mu (word 0) key
            (mldsa_verify_pure_prefix (bytelist_of_num ctxlen c))
            (bytelist_of_num mlen m) mu =
          mld_verify_mu 2592 key (2 + ctxlen)
            (num_of_bytelist(mld_domain_separation_prefix 0
                               (bytelist_of_num ctxlen c) []))
            mlen m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLDSA_VERIFY87_MU_VERIFY_MU; LENGTH_BYTELIST_OF_NUM;
               MLD_RV32_BYTELIST_OF_NUM_INV;
               MLDSA_VERIFY_PURE_PREFIX_DOMAIN_SEPARATION] THEN
  REPEAT AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[mld_domain_separation_prefix; LENGTH; LENGTH_BYTELIST_OF_NUM] THEN
  ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["msg",`m:int32`;
    "m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "context",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig m mlen ctx ctxlen pk sigb pkb M C (mf:int32) (mc:int32) pc
     base ra. D pc (word_add base (word 74576)) ra pk sig m ctx pkb sigb
     (bytelist_of_num mlen M) (bytelist_of_num ctxlen C) mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`]
   [MLD_FIPS204_MATRIX_TERMINATES_LIST;
    MLD_FIPS204_POLY_CHALLENGE_TERMINATES_LIST;
    ARITH]
   (MLD_RV32_POST_TAC ALL_TAC [mldsa_verify87_ok; MLD_RV32_VERIFY87_PURE_MU;
     LENGTH_BYTELIST_OF_NUM]));;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
