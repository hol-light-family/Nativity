(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
  verify_shake256_api_tac verify_shake256_87
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_DIGEST_CALL
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_PREFIX
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CORE_CALL
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_RETURN);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY87_SHAKE256_MU = prove
 (`!key ctxlen c mlen m.
      m < 2 EXP (8 * mlen)
      ==> mldsa_verify87_mu (word 0) key []
            (mld_domain_separation_prefix 12 (bytelist_of_num ctxlen c)
               (mldsa_h (bytelist_of_num mlen m) 64)) 0 =
          mld_verify_mu 2592 key 0 0 (ctxlen + 77)
            (num_of_bytelist(mld_domain_separation_prefix 12
               (bytelist_of_num ctxlen c)
               (bytelist_of_num 64 (num_of_bytelist
                  (list_of_seq (mld_shake256_byte mlen m) 64)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `list_of_seq (mld_shake256_byte mlen m) 64`
    BYTELIST_OF_NUM_OF_BYTELIST) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[mldsa_h; MLD_FIPS204_SHAKE256_BYTE] THEN
  REWRITE_TAC[MLDSA_VERIFY87_MU_VERIFY_MU; LENGTH; num_of_bytelist] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[mld_domain_separation_prefix; ARITH_EQ; LENGTH; LENGTH_APPEND;
              LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ; mld_prehash_oid] THEN
  ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "msg",`m:int32`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig m mlen ctx ctxlen pk sigb pkb M C (mf:int32) (mc:int32) pc
     base ra. D pc (word_add base (word 74640)) ra sig m ctx pk pkb sigb
     (bytelist_of_num mlen M) (bytelist_of_num ctxlen C) mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`]
   []
   (MLD_RV32_POST_TAC ALL_TAC [mldsa_verify87_ok;
     MLD_RV32_VERIFY87_SHAKE256_MU; LENGTH_BYTELIST_OF_NUM]));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
