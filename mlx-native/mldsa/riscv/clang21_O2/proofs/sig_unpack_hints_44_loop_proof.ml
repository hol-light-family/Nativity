(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_loop_spec.ml";;

let MLDSA44_HINT_INDEX_BOUNDS = prove
 (MLDSA44_HINT_INDEX_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `val((b:num->byte) (first+n))<256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `(b:num->byte) (first+n)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
    REWRITE_TAC[mldsa44_hint_index_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
    REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;CONTAINED_MODULO_LMOD;MOD_MOD_REFL;MOD_ADD_MOD] THEN
    MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA44_HINT_INDEX_PREFIX = prove
 (MLDSA44_HINT_INDEX_PREFIX_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!k:num. k<j+1 <=> k<j \/ k=j)` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC;REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]]);;

let MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP = prove
 (MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let address = prove
   (`!a:int32 j. 0<j ==> word_add (word_add a (word(j-1))) (word 1) = word_add a (word j)`,
    SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `0<j ==> j-1+1=j`]) in
  let shift = prove
   (`!v:byte. word_shl (word_zx v:int32) 2 = word(4*val v)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    SIMP_TAC[WORD_SHL_WORD;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH;MULT_SYM]) in
  let entry =
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[SUB_REFL;ENUMERATEL;APPEND;ARITH_RULE `~((first:num)<=k /\ k<first /\ p)`] in
  let finish =
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
  let body =
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `lo<j /\ j<stop /\ j<80 /\ j-1<80 /\ 0<j /\
                  val(word lo:int32)<val(word j:int32) /\
                  val((b:num->byte) (j-1))<val(b j)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `lo<first /\ first<=j /\ j<last /\ last<=stop /\ stop<=80
        ==> lo<4294967296 /\ j<4294967296`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes8(word_add a (word(j-1)))) s0 = (b:num->byte) (j-1) /\
                  read(memory :> bytes8(word_add a (word j))) s0 = b j` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `val((b:num->byte) j)<256 /\
                  aligned 4 (word_add h (word(4*val(b j))):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MP_TAC(ISPEC `(b:num->byte) j` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN
      ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i<256 /\ ~(i=val((b:num->byte) j)) ==>
        read(memory :> bytes32(word_add h (word(4*i)))) s0 =
          (if ?k. first<=k /\ k<j /\ val(b k)=i then word 1 else (x:num->int32) i)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    RV32_IMAGE_STEPS_TAC exec [3;4] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SIMP_RULE[] (prove
     (`!v:byte. val(word_zx v:int32) = val v`, SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH]))]) THEN
    MLDSA_SIGNING_BRANCH_TAC THEN RV32_IMAGE_STEPS_TAC exec [5] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[shift]) THEN RV32_IMAGE_STEPS_TAC exec (6--11) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;mldsa44_hint_index_events] THEN
    ASM_SIMP_TAC[address;ARITH_RULE `(j+1)-1=j`;GSYM WORD_ADD;
      ARITH_RULE `first<=j ==> (j+1)-first = (j-first)+1 /\ first+(j-first)=j`;
      ENUMERATEL_ADD1;GSYM APPEND_ASSOC;APPEND] THEN
    SUBGOAL_THEN `((word(j+1):int32) = word stop <=> j+1=stop) /\
                  ((word stop:int32) = word(j+1) <=> j+1=stop)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `j<stop /\ stop<=80 ==> j+1<4294967296 /\ stop<4294967296`] THEN
      MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_CASES_TAC `j+1=stop` THEN ASM_CASES_TAC `j+1<last` THEN
      ASM_CASES_TAC `(last:num)=stop` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      CONV_TAC WORD_RULE;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC (SPECL [`first:num`;`j:num`;`b:num->byte`;`x:num->int32`;`i:num`]
        MLDSA44_HINT_INDEX_PREFIX) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_CASES_TAC `i=val((b:num->byte) j)` THEN ASM_SIMP_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ABBREV_TAC `d = 4*val((b:num->byte) j)` THEN
      SUBGOAL_THEN `d+4<=1024` ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN ASM_ARITH_TAC;MONOTONE_MAYCHANGE_TAC]] in
  let inv = `\j s. read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read A0 s = word 1 /\ read A1 s = word j /\
           read A2 s = word_add a (word(j-1)) /\ read A3 s = word_add a (word j) /\
           (!k. k<80 ==> read(memory :> bytes8(word_add a (word k))) s = b k) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?k. first<=k /\ k<j /\ val(b k)=i then word 1 else x i)) /\
           read events s = APPEND
             (ENUMERATEL (j-first) (\k. mldsa44_hint_index_events a h pc stop b (first+k))) e` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_AUP2_TAC `first:num` `last:num` `pc+0x6dac`
    `pc+(if (last:num)=stop then 0x6d40 else 0x6dac)` inv THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC;entry;body;finish]);;
