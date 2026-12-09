(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_fips204_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_VERIFY44_PREHASH_CHECK = prove
 (MLDSA_VERIFY44_PREHASH_CHECK_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_domain_separation_prefix_length] THEN
  ASM_CASES_TAC `255 < c` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  ASM_CASES_TAC `h = 0` THEN ASM_REWRITE_TAC[mld_prehash_valid] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let MLDSA_VERIFY44_PREHASH_PREFIX = prove
 (MLDSA_VERIFY44_PREHASH_PREFIX_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(h = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `mld_prehash_valid h (LENGTH(ph:byte list))` THEN
    REWRITE_TAC[mld_prehash_valid] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[mld_domain_separation_prefix_length;
                  mld_domain_separation_prefix; hash_mldsa_verify; APPEND;
                  GSYM NOT_LE] THEN
  REWRITE_TAC[LENGTH; LENGTH_APPEND; mld_prehash_oid] THEN ARITH_TAC);;

let MLDSA_VERIFY44_PREHASH_FIPS204 = prove
 (MLDSA_VERIFY44_PREHASH_FIPS204_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLDSA_VERIFY44_PREHASH_CHECK] THEN
  ASM_CASES_TAC `mld_prehash_valid h (LENGTH(pl:byte list))` THEN
  ASM_CASES_TAC `255 < LENGTH(cl:byte list)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[hash_mldsa_verify;mld_verify_status;MLD_ERR_INVALID_ARG] THEN
    CONV_TAC WORD_REDUCE_CONV;
    SUBGOAL_THEN `LENGTH(cl:byte list) <= 255` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`h:num`;`cl:byte list`;`pl:byte list`]
      MLDSA_VERIFY44_PREHASH_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    ACCEPT_TAC(REWRITE_RULE[APPEND]
      (SPECL [`sg:num->byte`;`key:num->byte`;`[]:byte list`;
              `mld_domain_separation_prefix h cl pl`] MLDSA_VERIFY44_HASH_FIPS204));
    REWRITE_TAC[MLD_ERR_INVALID_ARG] THEN CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[MLD_ERR_INVALID_ARG] THEN CONV_TAC WORD_REDUCE_CONV]);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT,
  REWRITE_TAC[MLDSA_VERIFY44_PREHASH_FIPS204] THEN
  MATCH_ACCEPT_TAC(MLD_FIPS204_DISCHARGE
    MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT));;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT
   ["h",`val(hashalg:int32)`;
    "cl",`ctxl:byte list`;
    "pl",`phl:byte list`;
    "key",`\i. EL i (pkl:byte list)`;
    "sg",`\i. EL i (sigl:byte list)`]
   None
   []
   []
   (MLD_RV32_POST_TAC MLD_RV32_RET_TAC [MLD_RV32_LIST_OF_SEQ_EL;
     MLD_RV32_BYTELIST_OF_LIST; MLD_RV32_BYTELIST_PREFIX_64;
     MLD_RV32_VERIFY_STATUS_ZX]));;
