(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_lists_44_spec.ml";;

let MLDSA_SIGN44_FIPS_LIST_RESULT = prove
 (MLDSA_SIGN44_FIPS_LIST_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `mu=rv32_mldsa_mu ext skl ml prel` THEN
  SUBGOAL_THEN `LENGTH(mu:byte list)=64` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[rv32_mldsa_mu] THEN COND_CASES_TAC THEN
    REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ;LENGTH_MLDSA_SLICE];ALL_TAC] THEN
  SUBGOAL_THEN `list_of_seq (\j. EL j (skl:byte list)) 2560=skl` ASSUME_TAC THENL
   [ASM_MESON_TAC[LIST_OF_SEQ_EQ_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `bytelist_of_num 64 (num_of_bytelist mu)=mu /\ bytelist_of_num 32 (num_of_bytelist rndl)=rndl`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BYTELIST_OF_NUM_OF_BYTELIST];ALL_TAC] THEN
  MP_TAC(SPECL [`\j. EL j (skl:byte list)`;`num_of_bytelist(mu:byte list)`;`num_of_bytelist(rndl:byte list)`]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_LOOP_FIPS204_RESULT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MLDSA_SIGN44_DECLASS_OK] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `mu:byte list` NUM_OF_BYTELIST_BOUND) THEN MP_TAC(SPEC `rndl:byte list` NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[ARITH_RULE `256 EXP 32=2 EXP 256`;ARITH_RULE `256 EXP 64=2 EXP 512`] THEN MESON_TAC[]);;
