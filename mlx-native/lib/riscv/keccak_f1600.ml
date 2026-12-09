(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;
needs "spec/fips202/properties/keccak_f1600.ml";;

let rv32_keccak_list25 =
  let a = `A:int64 list` in mk_list(map (fun j ->
    list_mk_comb(`EL:num->int64 list->int64`,[mk_small_numeral j;a])) (0--24),`:int64`);;
let RV32_KECCAK_EXPAND25 = prove
 (mk_imp(`LENGTH(A:int64 list)=25`,mk_eq(`A:int64 list`,rv32_keccak_list25)),
  DISCH_TAC THEN GEN_REWRITE_TAC I [LIST_EQ] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN REWRITE_TAC[] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;
let RV32_KECCAK_MEMORY_LANES =
  let tm = `read (memory :> bytes(a,200)) s = num_of_wordlist (A:int64 list)` in
  let expand = GEN_REWRITE_CONV (RAND_CONV o RAND_CONV) [UNDISCH RV32_KECCAK_EXPAND25] in
  let th = (expand THENC BYTES_EQ_NUM_OF_WORDLIST_EXPAND_CONV THENC
    REWRITE_CONV[GSYM BYTES64_WBYTES] THENC ONCE_DEPTH_CONV (READ_MEMORY_SPLIT_CONV 1)) tm in
  GENL [`s:riscvstate`;`a:int32`;`A:int64 list`] (DISCH_ALL th);;
let KECCAK_NUM_WORDLIST_STATE = prove
 (`!S:1600 word. num_of_wordlist(wordlist_of_num 25 (val S):int64 list) = val S`,
  GEN_TAC THEN REWRITE_TAC[NUM_OF_WORDLIST_OF_NUM; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `S:1600 word` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`] THEN CONV_TAC NUM_REDUCE_CONV);;

let RV32_KECCAK_FINAL_STATE = prove
 (`!S:1600 word. val(keccak_f1600 S) =
      num_of_wordlist(keccak 24 (wordlist_of_num 25 (val S):int64 list))`,
  GEN_TAC THEN ABBREV_TAC `A:int64 list = wordlist_of_num 25 (val(S:1600 word))` THEN
  SUBGOAL_THEN `LENGTH(A:int64 list) = 25` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[LENGTH_WORDLIST_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPEC `A:int64 list` KECCAK_F1600_BRIDGE) THEN
  ASM_SIMP_TAC[KECCAK_STATE_TABLE; LENGTH_KECCAK] THEN
  SUBGOAL_THEN `num_of_wordlist(A:int64 list) = val(S:1600 word)` SUBST1_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[KECCAK_NUM_WORDLIST_STATE]; ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `keccak 24 A` NUM_OF_WORDLIST_BOUND) THEN
  ASM_SIMP_TAC[LENGTH_KECCAK; DIMINDEX_64; DIMINDEX_CONV `dimindex(:1600)`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RV32_KECCAK_LANE_READ = prove
 (`!a:int32 (l:int64 list) n j s:riscvstate.
     read (memory :> bytes(a,8 * n)) s = num_of_wordlist l /\ LENGTH l = n /\ j < n
     ==> read (memory :> bytes64(word_add a (word(8 * j)))) s = EL j l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(ISPECL [`l:int64 list`; `j:num`] NUM_OF_WORDLIST_EL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM(fun th ->
    if is_eq(concl th) && can (term_match [] `read c s`) (lhs(concl th))
    then REWRITE_TAC[GSYM th] else failwith "read") THEN
  REWRITE_TAC[BYTES64_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `64 * j = 8 * (8 * j)`;
     ARITH_RULE `18446744073709551616 = 2 EXP (8 * 8)`; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_KECCAK_PAIR_CONSTANTS = prove
 (`!s tab i. i < 12 /\ read (memory :> bytes(tab,192)) s = num_of_wordlist round_constants ==>
     read (memory :> bytes32(word_sub (word_add tab (word(16*i+8))) (word 8))) s =
        word_subword (EL (2*i) round_constants) (0,32) /\
     read (memory :> bytes32(word_sub (word_add tab (word(16*i+8))) (word 4))) s =
        word_subword (EL (2*i) round_constants) (32,32) /\
     read (memory :> bytes32(word_add tab (word(16*i+8)))) s =
        word_subword (EL (2*i+1) round_constants) (0,32) /\
     read (memory :> bytes32(word_add (word_add tab (word(16*i+8))) (word 4))) s =
        word_subword (EL (2*i+1) round_constants) (32,32)`,
  let len = (REWRITE_CONV[round_constants] THENC LENGTH_CONV) `LENGTH round_constants` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`tab:int32`; `round_constants`; `24`; j; `s:riscvstate`]
             RV32_KECCAK_LANE_READ) THEN ASM_REWRITE_TAC[len; ARITH_RULE `8*24=192`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(READ_MEMORY_SPLIT_CONV 1))])
    [`2*i+1`; `2*i`] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add tab (word(16*i+8))) (word 8):int32 = word_add tab (word(8*(2*i)))`;
              WORD_RULE `word_sub (word_add tab (word(16*i+8))) (word 4):int32 =
                         word_add (word_add tab (word(8*(2*i)))) (word 4)`;
              ARITH_RULE `8*(2*i+1) = 16*i+8`] THEN RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `8*(2*i+1)=16*i+8`]) THEN ASM_REWRITE_TAC[]);;
let RV32_KECCAK_LOOP_TEST = prove
 (`!tab:int32 i. i<12 ==>
      (word_add (word_add tab (word(16*i+8))) (word 16) = word_add tab (word 200) <=> i+1=12)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; RISCV_WORD_ADD_LCANCEL_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV);;
