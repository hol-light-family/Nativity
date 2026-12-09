(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_internal_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_restate_87.ml";;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT =
  mldsa87_signing_discharge_challenge
    (MP MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE
        MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESPONSE);;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT  =
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT  =
  mldsa_signing_public_projection true MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT
   ["h",`val(hashalg:int32)`;
    "pl",mld_rv32_vars `bytelist_of_num phlen u_PH`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "rndl",mld_rv32_vars `bytelist_of_num 32 u_RND`;
    "skl",`list_of_seq (skb:num->byte) 4896`]
   None
   [mld_rv32_vars `u_RND < 2 EXP 256`]
   []
   (MLD_RV32_POST_TAC (MLD_RV32_SIGN_POST_TAC MLD_RV32_SIGN87_LEMMAS)
     MLD_RV32_SIGN87_THS));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["h",`val(hashalg:int32)`;
    "pl",mld_rv32_vars `bytelist_of_num phlen u_PH`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "rndl",mld_rv32_vars `bytelist_of_num 32 u_RND`;
    "skl",`list_of_seq (skb:num->byte) 4896`]
   (Some `\tr. \sig ph phlen ctx ctxlen rnd sk (hashalg:int32) rho dcl
     (mf:int32) (mc:int32) pc base ra.
     tr sig ph phlen ctx ctxlen rnd sk (val hashalg) pc
       (word_add base (word 112400)) ra
       (word_and (word_sub (word_add base (word 112400)) (word 384))
                 (word 4294967264))
       (if ~mld_prehash_valid (val hashalg) phlen \/ 255 < ctxlen
        then word 4294967287
        else if (?n. FST(SND(dcl n)) = 24) then word 0
        else word 4294967292)
       rho dcl`)
   [mld_rv32_vars `u_RND < 2 EXP 256`]
   []
   (MLD_RV32_POST_TAC
     (RULE_ASSUM_TAC(REWRITE_RULE[MLD_RV32_PH_ERR]) THEN
      MLD_RV32_SIGN_POST_TAC (MLD_RV32_SIGN_MU_SEQ :: MLD_RV32_SIGN87_LEMMAS))
     MLD_RV32_SIGN87_THS));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
