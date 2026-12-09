(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_buffer_spec.ml";;

let MLDSA_ETA_WORDS_STEP = prove
 (MLDSA_ETA_WORDS_STEP_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;mldsa_rv32_eta_words;MLD_REJ_ETA_LIST_SUC;LENGTH_SUB_LIST;SUB_0] THEN
  ABBREV_TAC `ws=mld_rej_eta_list eta b i` THEN ABBREV_TAC `t=mld_rej_eta_nibble b i` THEN
  ASM_CASES_TAC `mld_rej_eta_valid eta t` THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
  ASM_CASES_TAC `LENGTH(ws:int32 list)<256-off` THENL
   [SUBGOAL_THEN `off+MIN (256-off) (LENGTH(ws:int32 list))<256` (fun th->REWRITE_TAC[th]) THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(ws:int32 list)<=256-off /\ LENGTH(APPEND ws [mld_rej_eta_coeff eta t])<=256-off` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN ASM_ARITH_TAC;ASM_SIMP_TAC[SUB_LIST_REFL]];
    SUBGOAL_THEN `~(off+MIN (256-off) (LENGTH(ws:int32 list))<256) /\ 256-off<=LENGTH ws` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT]]]);;

let MLDSA_ETA_WORDS_LENGTH = prove
 (MLDSA_ETA_WORDS_LENGTH_STMT,
  REWRITE_TAC[mldsa_rv32_eta_words;LENGTH_SUB_LIST;SUB_0]);;

let MLDSA_ETA_BUFFER_APPEND  =
  let value32=CONV_RULE (DEPTH_CONV NUM_DIV_CONV) (REWRITE_RULE[GSYM BYTES32_WBYTES;DIMINDEX_32]
    (INST_TYPE [`:32`,`:N`] VAL_READ_WBYTES)) in
  prove
  (`!s:riscvstate a off (ws:int32 list) keep v.
     read(memory :> bytes(word_add a (word(4*off)),4*LENGTH ws)) s=num_of_wordlist ws /\
     (keep ==> read(memory :> bytes32(word_add a (word(4*(off+LENGTH ws))))) s=v) ==>
     let next=if keep then APPEND ws [v] else ws in
     read(memory :> bytes(word_add a (word(4*off)),4*LENGTH next)) s=num_of_wordlist next`,
   REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   REWRITE_TAC[LENGTH_APPEND;LENGTH;ARITH_RULE `4*(n+SUC 0)=4*n+4`;NUM_OF_WORDLIST_APPEND;NUM_OF_WORDLIST_SING;DIMINDEX_32;
               READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE;GSYM value32;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM LEFT_ADD_DISTRIB] THEN
   ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*(4*n)=32*n`;num_of_wordlist;MULT_CLAUSES;ADD_CLAUSES]);;

let MLDSA_ETA_BUFFER_BYTE = prove
 (MLDSA_ETA_BUFFER_BYTE_STMT,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`b:num->byte`
    then REWRITE_TAC[SYM th;mldsa_rv32_buffer_byte] else failwith "buffer bytes") THEN
  MATCH_MP_TAC(SPECL [`src:int32`;`len:num`;`B:num`] READ_MEMORY_BYTES8_OF_NUM) THEN ASM_REWRITE_TAC[]);;

let MLDSA_ETA_BUFFER_STEP = prove
 (MLDSA_ETA_BUFFER_STEP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `off<=256` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  let step i=MATCH_MP(SPECL[`eta:num`;`off:num`;`b:num->byte`;i] MLDSA_ETA_WORDS_STEP) (ASSUME `off<=256`) in
  let lower=`mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i))` and upper=`mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i+1))` in
  let l=`mldsa_rv32_eta_words eta off b (2*i)` and l'=`mldsa_rv32_eta_words eta off b (2*i+1)` in
  let local n=list_mk_comb(`mld_rej_eta_coeff`,[`eta:num`;list_mk_comb(`mld_rej_eta_nibble`,[`b:num->byte`;n])]) in
  let add l keep v=REWRITE_RULE[LET_DEF;LET_END_DEF](SPECL[`s:riscvstate`;`a:int32`;`off:num`;l;keep;v] MLDSA_ETA_BUFFER_APPEND) in
  MP_TAC(add l lower (local `2*i`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF](step `2*i`)) THEN
  ABBREV_TAC `n=off+LENGTH(mldsa_rv32_eta_words eta off b (2*i))` THEN
  SUBGOAL_THEN `off+LENGTH(mldsa_rv32_eta_words eta off b (2*i+1)) =
    (if mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i)) then n+1 else n)` ASSUME_TAC THENL
   [ASM_CASES_TAC lower THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_ASSOC;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `read(memory :> bytes(word_add a (word(4*off)),4*LENGTH(mldsa_rv32_eta_words eta off b (2*i+1)))) s =
    num_of_wordlist(mldsa_rv32_eta_words eta off b (2*i+1))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  let next=`off+LENGTH(mldsa_rv32_eta_words eta off b (2*i+1))` in
  MP_TAC(add l' (mk_conj(upper,mk_binop `(<):num->num->bool` next `256`)) (local `2*i+1`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2*(i+1)=(2*i+1)+1`;REWRITE_RULE[LET_DEF;LET_END_DEF](step `2*i+1`)] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_ASSOC;ARITH] THEN
  ASM_CASES_TAC lower THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_ASSOC;ARITH]);;

let MLDSA_ETA_PASS_DECISIONS = prove
 (MLDSA_ETA_PASS_DECISIONS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_rej_eta_declass] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ;mldsa_rv32_eta_count;MLDSA_ETA_WORDS_LENGTH] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLD_SUB_LIST_LIST_OF_SEQ;ARITH_RULE `i<=g ==> 2*i<=2*g`;LENGTH_MLD_REJ_ETA_LIST];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `i<g ==> 2*i<2*g /\ 2*i+1<2*g`]]);;

let MLDSA_ETA_COUNTER_FROM_BITS = prove
 (MLDSA_ETA_COUNTER_FROM_BITS_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ABBREV_TAC `g=mld_rej_eta_bytes eta 256 off b len` THEN
  MP_TAC(SPECL[`eta:num`;`off:num`;`b:num->byte`;`len:num`;`g:num`;`D:bool list`] MLDSA_ETA_PASS_DECISIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(SPEC `g:num` (el 1 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[MLD_REJ_ETA_CTR;ARITH_RULE `(2*g) DIV 2=g`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_ETA_WORDS_LENGTH;LE_REFL]) THEN ASM_REWRITE_TAC[]);;

let MLDSA_ETA_COUNTER_BOUND = prove
 (MLDSA_ETA_COUNTER_BOUND_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `mldsa_rv32_eta_count off D i<=256` ASSUME_TAC THENL
   [REWRITE_TAC[mldsa_rv32_eta_count] THEN ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC]);;
