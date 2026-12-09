(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_padding_spec.ml";;

let MLDSA44_HINT_PADDING_BOUNDS = prove
 (MLDSA44_HINT_PADDING_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa44_hint_padding_event] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA44_HINT_PADDING_COUNTER = prove
 (MLDSA44_HINT_PADDING_COUNTER_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `80-i = (80-(i+1))+1` (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM_ARITH_TAC;REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let MLDSA44_HINT_PADDING_BRANCH = prove
 (MLDSA44_HINT_PADDING_BRANCH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_NEG_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;VAL_WORD_0;DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `80-i<4294967296`] THEN ARITH_TAC);;

let MLDSA44_HINT_PADDING_STOP = prove
 (MLDSA44_HINT_PADDING_STOP_STMT,
  REPEAT STRIP_TAC THEN
  MP_TAC (fst(EQ_IMP_RULE(BETA_RULE
    (SPEC `\i:num. start<=i /\ i<=80 /\ (i=80 \/ ~((b:num->byte) i=word 0))` num_WOP)))) THEN
  ANTS_TAC THENL [EXISTS_TAC `80` THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `stop:num`
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (LABEL_TAC "least"))) THEN
  EXISTS_TAC `stop:num` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j<=80` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REMOVE_THEN "least" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ASM_MESON_TAC[LT_REFL]]);;

let MLDSA_SIG_UNPACK_HINTS_44_PADDING = prove
 (MLDSA_SIG_UNPACK_HINTS_44_PADDING_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let scan = `ENUMERATEL (stop-start) (\j. mldsa44_hint_padding_event a pc (start+j))` in
  let bad = `[EventJump(word(pc+0x6d68),word(pc+0x6dbc),T);EventLoad(word_add a (word stop):int32,1)]` in
  let zx_zero = BITBLAST_RULE `(word_zx (v:byte):int32) = word 0 <=> v = word 0` in
  let failure =
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read(memory :> bytes8(word_add a (word stop))) s0 = (b:num->byte) stop /\
                  ~(b stop = word 0)` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[zx_zero;GSYM APPEND_ASSOC;MEMACCESS_INBOUNDS_APPEND;APPEND] THEN
    DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC in
  let success =
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SUB_REFL;WORD_NEG_0] THEN
      MATCH_MP_TAC MLDSA44_HINT_PADDING_BOUNDS THEN ASM_ARITH_TAC;
      SUBSUMED_ID_MAYCHANGE_TAC] in
  let run last finish =
    ENSURES_WHILE_AUP2_TAC `start:num` `stop:num` `pc+0x6d64` last
    `\i s. read A0 s = word_neg(word(80-i)) /\ read A1 s = word_add a (word i) /\
           (!j. j<80 ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
           read events s = APPEND
             (ENUMERATEL (i-start) (\j. mldsa44_hint_padding_event a pc (start+j))) e` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_REFL;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `i<80 /\ i+1<=80 /\ read(memory :> bytes8(word_add a (word i))) s0 = word 0`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i<stop /\ stop<=80 ==> i<80 /\ i+1<=80`];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[WORD_ZX_0;MLDSA44_HINT_PADDING_COUNTER;MLDSA44_HINT_PADDING_BRANCH] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `start<=i ==> (i+1)-start = (i-start)+1 /\ start+(i-start)=i`;
      ENUMERATEL_ADD1;mldsa44_hint_padding_event;GSYM APPEND_ASSOC;APPEND] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN finish] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `stop=80` THENL
   [EXISTS_TAC scan THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN run `pc+0x6d78` success;
    EXISTS_TAC (list_mk_icomb "APPEND" [bad;scan]) THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `stop<80` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `start:num=stop` THENL
     [ASM_REWRITE_TAC[SUB_REFL;ENUMERATEL;APPEND_NIL] THEN failure;
      run `pc+0x6d64`
        (SUBGOAL_THEN `memaccess_inbounds (ENUMERATEL (stop-start)
          (\j. mldsa44_hint_padding_event a pc (start+j))) [a,80] []` ASSUME_TAC THENL
           [MATCH_MP_TAC MLDSA44_HINT_PADDING_BOUNDS THEN ASM_ARITH_TAC;failure])]]);;

let MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT = prove
 (MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let init row =
    REWRITE_TAC[C_RETURN] THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--3) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if row then RV32_IMAGE_STEPS_TAC exec [4;5] THEN MLDSA_SIGNING_BRANCH_TAC else ALL_TAC) in
  let conclude =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
    REPEAT CONJ_TAC THEN
    (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC) in
  let finish guard =
    RULE_ASSUM_TAC(fun th -> if concl th=guard then th else REWRITE_RULE[ASSUME guard] th) THEN
    RV32_IMAGE_STEPS_TAC exec [11] THEN conclude in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((word row:int32) = word 3 <=> row=3) /\
                (79 < val (word n:int32) <=> n=80)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[GSYM VAL_EQ];ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `row<4 ==> row<4294967296`;
      ARITH_RULE `n<=80 ==> n<4294967296`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `row=3` THENL
   [ASM_CASES_TAC `n=80` THENL
     [META_EXISTS_TAC THEN GEN_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `~(80<=j /\ j<80)`] THEN init true THEN conclude;
      ALL_TAC];
    META_EXISTS_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN init false THEN conclude] THEN
  SUBGOAL_THEN `n<80` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC (SPECL [`n:num`;`b:num->byte`] MLDSA44_HINT_PADDING_STOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `stop:num` STRIP_ASSUME_TAC) THEN
  MP_TAC (SPECL [`word_add sig (word 2336):int32`;`pc:num`;`n:num`;`stop:num`;`b:num->byte`]
    MLDSA_SIG_UNPACK_HINTS_44_PADDING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `scan_events:(32 address_uarch_event)list` (LABEL_TAC "scan")) THEN
  SUBGOAL_THEN `(!j. n<=j /\ j<80 ==> (b:num->byte) j=word 0) <=> stop=80` ASSUME_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `stop=80` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `stop<80` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[]];
      DISCH_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `let before_scan =
      APPEND (scan_events:(32 address_uarch_event)list) [EventJump(word(pc+0x6d50),word(pc+0x6d54),F);
                          EventJump(word(pc+0x6d48),word(pc+0x6d4c),F)] in
    if stop=80 then CONS (EventJump(word(pc+0x6d78),word(pc+0x6dc0),T)) before_scan
    else before_scan` THEN
  GEN_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN init true THEN
  RV32_IMAGE_STEPS_TAC exec (6--9) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_RULE `word_add (word_add (word n) sig) (word 2336):int32 =
               word_add (word_add sig (word 2336)) (word n)`]) THEN
  SUBGOAL_THEN `word_add (word n) (word 4294967216):int32 = word_neg(word(80-n))` ASSUME_TAC THENL
   [SUBGOAL_THEN `n+(80-n)=80` MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `word:num->int32`) THEN
    REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 80):int32`)] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> REWRITE_RULE[ASSUME `word_add (word n) (word 4294967216):int32 = word_neg(word(80-n))`] th) THEN
  REMOVE_THEN "scan" (MP_TAC o SPEC `read events s9:(32 address_uarch_event)list`) THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s10" THEN
  ASM_CASES_TAC `stop=80` THENL [finish `stop=80`;finish `~(stop=80)`]);;
