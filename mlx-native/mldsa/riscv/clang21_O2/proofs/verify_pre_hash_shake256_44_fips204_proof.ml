(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_fips204_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_VERIFY44_SHAKE256_PREHASH_LENGTH = prove
 (MLDSA_VERIFY44_SHAKE256_PREHASH_LENGTH_STMT,
  REWRITE_TAC[mldsa_h; LENGTH_LIST_OF_SEQ]);;

let MLDSA_VERIFY44_SHAKE256_PREHASH_OID = prove
 (MLDSA_VERIFY44_SHAKE256_PREHASH_OID_STMT,
  REWRITE_TAC[mld_prehash_oid; mldsa_oid] THEN CONV_TAC NUM_REDUCE_CONV);;

let MLDSA_VERIFY44_SHAKE256_PREHASH_FIPS204 = prove
 (MLDSA_VERIFY44_SHAKE256_PREHASH_FIPS204_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`sg:num->byte`;`key:num->byte`;`12`;`cl:byte list`;
                `mldsa_h (m:byte list) 64`]
    MLDSA_VERIFY44_PREHASH_FIPS204) THEN
  REWRITE_TAC[MLDSA_VERIFY44_SHAKE256_PREHASH_OID] THEN
  DISCH_THEN(fun th ->
    MP_TAC(REWRITE_RULE[mld_prehash_valid; mld_prehash_length;
                        mld_domain_separation_prefix_length]
      (SPEC_ALL th))) THEN
  REWRITE_TAC[MLDSA_VERIFY44_SHAKE256_PREHASH_LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `255 < LENGTH(cl:byte list)` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT,
  REWRITE_TAC[MLDSA_VERIFY44_SHAKE256_PREHASH_FIPS204] THEN
  MATCH_ACCEPT_TAC(MLD_FIPS204_DISCHARGE
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT));;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT
   ["msg",`m:int32`;
    "m",`ml:byte list`;
    "cl",`ctxl:byte list`;
    "key",`\i. EL i (pkl:byte list)`;
    "sg",`\i. EL i (sigl:byte list)`]
   None
   []
   []
   (MLD_RV32_POST_TAC MLD_RV32_RET_TAC [MLD_RV32_LIST_OF_SEQ_EL;
     MLD_RV32_BYTELIST_OF_LIST; MLD_RV32_BYTELIST_PREFIX_64;
     MLD_RV32_VERIFY_STATUS_ZX]));;
