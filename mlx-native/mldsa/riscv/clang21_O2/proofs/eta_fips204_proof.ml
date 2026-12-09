(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_fips204_spec.ml";;

let MLDSA_ETA_BUFFER_FIPS204 = prove
 (MLDSA_ETA_BUFFER_FIPS204_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i<256 ==> read(memory :> bytes32(word_add p (word(4*i)))) s=
      mld_poly_uniform_eta eta (num_of_bytelist raw) nonce i` ASSUME_TAC THENL
   [ASM_MESON_TAC[MLDSA_RV32_READ_POLY_COEFF];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`eta:num`;`num_of_bytelist raw`;`nonce:byte`] MLD_FIPS204_POLY_UNIFORM_ETA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MP_TAC(ISPEC `raw:byte list` NUM_OF_BYTELIST_BOUND) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `bytelist_of_num 64 (num_of_bytelist raw)=raw` (fun th->REWRITE_TAC[th]) THENL
      [ASM_MESON_TAC[BYTELIST_OF_NUM_OF_BYTELIST];DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[mldsa_poly;FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[MLD_FIPS204_POLY_UNIFORM_ETA_BOUND]]);;
