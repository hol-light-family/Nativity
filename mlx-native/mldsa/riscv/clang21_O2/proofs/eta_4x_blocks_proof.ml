(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_blocks_spec.ml";;

let MLDSA_ETA_PREFIX_COUNT = prove
 (MLDSA_ETA_PREFIX_COUNT_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[mldsa_rv32_eta_prefix;mldsa_rv32_eta_prefix_count;MLDSA_ETA_WORDS_LENGTH;mldsa_rv32_eta_count;SUB_0;ADD_CLAUSES] THEN
  ASM_SIMP_TAC[MLD_POLY_UNIFORM_ETA_COUNT]);;

let MLDSA_ETA_PREFIX_BOUND = prove
 (MLDSA_ETA_PREFIX_BOUND_STMT,
  REWRITE_TAC[mldsa_rv32_eta_prefix_count;mldsa_rv32_eta_count] THEN ARITH_TAC);;

let MLDSA_ETA_BLOCK_MODEL = prove
 (MLDSA_ETA_BLOCK_MODEL_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  FIRST_ASSUM(fun th->MAP_EVERY(fun t->ASSUME_TAC(MATCH_MP(SPECL[`eta:num`;`M:num`;`D:bool list`;t] MLDSA_ETA_PREFIX_COUNT)th))[`k:num`;`k+n:num`]) THEN
  FIRST_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL[`eta:num`;`M:num`;`k:num`;`n:num`] MLDSA_ETA_SHAKE_BLOCK_PASS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM mldsa_rv32_eta_state;GSYM mldsa_rv32_eta_block;GSYM mldsa_rv32_eta_prefix] THEN
  ASM_REWRITE_TAC[GSYM mldsa_rv32_eta_block_bits] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b=mldsa_rv32_buffer_byte(mldsa_rv32_eta_block M k n)` THEN
  ABBREV_TAC `c=mldsa_rv32_eta_prefix_count D k` THEN ABBREV_TAC `ds=mldsa_rv32_eta_block_bits D k n` THEN
  SUBGOAL_THEN `mld_rej_eta_bytes eta 256 c b (136*n)=LENGTH(ds:bool list) DIV 2` ASSUME_TAC THENL
   [UNDISCH_TAC `mld_rej_eta_declass eta 256 c b (136*n)=ds` THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:bool list->num`) THEN REWRITE_TAC[mld_rej_eta_declass;LENGTH_LIST_OF_SEQ] THEN ARITH_TAC;ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP(SPECL[`eta:num`;`c:num`;`b:num->byte`;`136*n`;`ds:bool list`] MLDSA_ETA_COUNTER_FROM_BITS)) THEN
  ASM_MESON_TAC[]);;

let MLDSA_ETA_PREFIX_DONE = prove
 (MLDSA_ETA_PREFIX_DONE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(mldsa_rv32_eta_prefix eta M k)=256` ASSUME_TAC THENL
   [ASM_MESON_TAC[MLDSA_ETA_PREFIX_COUNT];ALL_TAC] THEN
  REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  REWRITE_TAC[mldsa_rv32_eta_prefix] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[mldsa_rv32_eta_prefix]) THEN ASM_SIMP_TAC[MLDSA_ETA_WORDS_EL] THEN
  REWRITE_TAC[mld_rej_eta_poly] THEN FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP MLD_REJ_ETA_TERMINATES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_ETA_WORDS_LENGTH;SUB_0]) THEN
  W(fun (_,w)->let n=last(snd(strip_comb(rand(lhs w)))) and m=last(snd(strip_comb(rand(rhs w)))) in
    ASM_CASES_TAC(mk_binop `(<=):num->num->bool` m n)) THENL [ALL_TAC;CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC EL_MLD_REJ_ETA_LIST_PREFIX THEN ASM_ARITH_TAC);;
