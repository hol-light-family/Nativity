(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_scan_spec.ml";;

let MLDSA_HINT_ORDER_STOP_65_87 = prove
 (MLDSA_HINT_ORDER_STOP_65_87_STMT,
  REPEAT STRIP_TAC THEN
  MP_TAC (fst(EQ_IMP_RULE(BETA_RULE
    (SPEC `\j:num. lo<j /\ j<=stop /\ (j=stop \/ ~(val((b:num->byte)(j-1))<val(b j)))`
      num_WOP)))) THEN
  ANTS_TAC THENL [EXISTS_TAC `stop:num` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `last:num`
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (LABEL_TAC "least"))) THEN
  EXISTS_TAC `last:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j<=stop` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REMOVE_THEN "least" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ASM_MESON_TAC[LT_REFL]]);;

let MLDSA_HINT_INDEX_SPLIT_65_87 = prove
 (MLDSA_HINT_INDEX_SPLIT_65_87_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!k:num. lo<=k <=> lo+1<=k \/ k=lo)` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC;REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]]);;

let MLDSA_SIG_UNPACK_HINTS_65_FIRST_INDEX_STMT,MLDSA_SIG_UNPACK_HINTS_65_FIRST_INDEX,
    MLDSA_SIG_UNPACK_HINTS_65_INDEX_RESULT  =
  mldsa_sig_unpack_hints_scan `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 3248 2047 0xc454 0xc4e4 0xc478 0xc4f4 14
    mldsa65_hint_index_events MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP
    MLDSA65_HINT_INDEX_BOUNDS MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST;;

let MLDSA_SIG_UNPACK_HINTS_87_FIRST_INDEX_STMT,MLDSA_SIG_UNPACK_HINTS_87_FIRST_INDEX,
    MLDSA_SIG_UNPACK_HINTS_87_INDEX_RESULT  =
  mldsa_sig_unpack_hints_scan `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 4544 4096 0x10890 0x10928 0x108b4 0x10938 15
    mldsa87_hint_index_events MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP
    MLDSA87_HINT_INDEX_BOUNDS MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST;;
