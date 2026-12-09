(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  =
  let entry_pc,finish = layout_range "mldsa87_verify_internal" in
  let entry = MLDSA_VERIFY_INTERNAL_87_ENTRY_AND_DECODE_Z in
  let ext_entry = mldsa_verify_entry_without_message_range entry
    (MLDSA_VERIFY_ENTRY_DECODE_TAC MLDSA_VERIFY_INTERNAL_87_ENTRY_AFTER_MEMCPY
       MLDSA_VERIFY_INTERNAL_87_DECODE_Z mldsa_verify87_local_sp
       (entry_pc,0x13e74,0x10e00,0xec20,0x10860)) in
  mldsa_verify_internal_large_full
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    entry_pc finish 0x121c0 0x10de0 2592 4627 64 4480 7 524168
    mldsa_verify87_local_sp entry ext_entry MLDSA_VERIFY_INTERNAL_87_BODY;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY87_MU = prove
 (`!ext key prelen pre mlen m mu.
      pre < 2 EXP (8 * prelen) /\ m < 2 EXP (8 * mlen)
      ==> mldsa_verify87_mu ext key (bytelist_of_num prelen pre)
            (bytelist_of_num mlen m) mu =
          if ext = word 0 then mld_verify_mu 2592 key prelen pre mlen m
          else mu`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MLDSA_VERIFY87_MU_VERIFY_MU; LENGTH_BYTELIST_OF_NUM] THEN
    ASM_SIMP_TAC[MLD_RV32_BYTELIST_OF_NUM_INV];
    ASM_REWRITE_TAC[mldsa_verify87_mu]]);;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["msg",`m:int32`;
    "m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "p",mld_rv32_vars `bytelist_of_num prelen u_PRE`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`;
    "external_mu",mld_rv32_vars `u_M MOD 2 EXP 512`]
   (Some `\D. \sig m mlen pre prelen pk ext sigb pkb M PRE (mf:int32) pc base
     ra. D pc (word_add base (word 74176)) ra pk sig m pre ext pkb sigb
     (bytelist_of_num prelen PRE) (bytelist_of_num mlen M) (M MOD 2 EXP 512)
     mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`;
    mld_rv32_vars `u_PRE < 2 EXP (8 * prelen)`]
   []
   (MLD_RV32_POST_TAC (MLD_RV32_CASES_TAC `ext:int32 = word 0`)
     [mldsa_verify87_ok; MLD_RV32_VERIFY87_MU]));;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
