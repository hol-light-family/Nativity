(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signature_internal_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_restate_87.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT =
  mldsa87_signing_discharge_challenge
    (MP MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE
        MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESPONSE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT  =
  mldsa_signing_public_projection false MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT  =
  mldsa_signing_public_projection true MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["coins",`rnd:int32`;
    "skl",`list_of_seq (skb:num->byte) 4896`;
    "ml",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "prel",mld_rv32_vars `bytelist_of_num prelen u_PRE`;
    "rndl",mld_rv32_vars `bytelist_of_num 32 u_RND`]
   (Some `\de. \sig m mlen pre prelen rnd sk ext rho dc (mf:int32) (mc:int32)
     pc base ra. de sig m mlen pre prelen sk rnd ext rho dc pc (word_add base
     (word 112000)) ra`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`;
    mld_rv32_vars `u_PRE < 2 EXP (8 * prelen)`;
    mld_rv32_vars `u_RND < 2 EXP 256`]
   []
   (MLD_RV32_POST_TAC (MLD_RV32_SIGN_POST_TAC MLD_RV32_SIGN87_LEMMAS)
     MLD_RV32_SIGN87_THS));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
