(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signature_pre_hash_shake256_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_restate_44.ml";;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  =
  mldsa_sign44_native_public MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    (prove(mldsa_sign44_native_wrapper_template MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
       mldsa_sign_shake256_tac ~observation:mldsa_sign44_native_model ~result:MLDSA_SIGN44_NATIVE_XOF_RESULT
         MLDSA_SIGN44_XOF_EXEC (layout "mldsa44_signature_pre_hash_shake256")
           (layout "mldsa44_signature_internal") (layout "rodata_mld_get_hash_oid44_oid_map_shake256") 44 rv32_mldsa44_native_core_full MLDSA_SIGN44_XOF_OID));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT  =
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT  =
  mldsa_signing_public_projection true MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT
   ["ml",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "rndl",mld_rv32_vars `bytelist_of_num 32 u_RND`;
    "skl",`list_of_seq (skb:num->byte) 2560`]
   None
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`; mld_rv32_vars `u_RND < 2 EXP 256`]
   []
   (MLD_RV32_POST_TAC (MLD_RV32_SIGN_POST_TAC MLD_RV32_SIGN44_LEMMAS)
     MLD_RV32_SIGN44_THS));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["ml",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "rndl",mld_rv32_vars `bytelist_of_num 32 u_RND`;
    "skl",`list_of_seq (skb:num->byte) 2560`]
   (Some `\tr. \sig m mlen ctx ctxlen rnd sk rho dcl
     (mf:int32) (mc:int32) pc base ra.
     tr sig m mlen ctx ctxlen rnd sk pc
       (word_add base (word 49712)) ra
       (word_and (word_sub (word_add base (word 49712)) (word 448))
                 (word 4294967264))
       (if 255 < ctxlen then word 4294967287
        else if (?n. FST(SND(dcl n)) = 13) then word 0
        else word 4294967292)
       rho dcl`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`;
    mld_rv32_vars `u_RND < 2 EXP 256`]
   []
   (MLD_RV32_POST_TAC
     (MLD_RV32_SIGN_POST_TAC (MLD_RV32_SIGN_MU_SEQ :: MLD_RV32_SIGN44_LEMMAS))
     MLD_RV32_SIGN44_THS));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
