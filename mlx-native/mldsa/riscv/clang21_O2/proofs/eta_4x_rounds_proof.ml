(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rounds_spec.ml";;

let MLDSA_ETA_ACTIVE_LANE = prove
 (MLDSA_ETA_ACTIVE_LANE_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[mldsa_rv32_eta_prefix_count;mldsa_rv32_eta_count;SUB_0;ADD_CLAUSES] THEN
  ASM_SIMP_TAC[MLD_POLY_UNIFORM_ETA_COUNT] THEN REWRITE_TAC[ARITH_RULE `MIN 256 n<256 <=> n<256`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLD_POLY_UNIFORM_ETA_DECLASS) THEN
  ABBREV_TAC `D=mld_poly_uniform_eta_declass eta f` THEN
  ASM_CASES_TAC `272*k<LENGTH(D:bool list)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MATCH_MP_TAC o SPEC `136*k` o check(fun th->is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      is_binop `(<):num->num->bool` (rand(snd(strip_forall(concl th)))))) THEN ASM_ARITH_TAC;
    MP_TAC(SPECL[`eta:num`;`f:num->byte`;`LENGTH(D:bool list)`;`2*(136*k)`] LENGTH_MLD_REJ_ETA_LIST_MONO) THEN
    ASM_ARITH_TAC]);;

let MLDSA_ETA_ACTIVE_ROUNDS = prove
 (MLDSA_ETA_ACTIVE_ROUNDS_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[mldsa_rv32_eta_active;mldsa_rv32_eta_rounds;
    MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  MAP_EVERY(fun n->let j=mk_small_numeral n in
    MP_TAC(SPECL[`eta:num`;mk_comb(`\j:num. mld_shake256_stream 66 (M j)`,j);mk_comb(`D:num->bool list`,j);`k:num`]
      MLDSA_ETA_ACTIVE_LANE) THEN BETA_TAC THEN ANTS_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;DISCH_THEN SUBST1_TAC])(0--3) THEN ARITH_TAC);;
