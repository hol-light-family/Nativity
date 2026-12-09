(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_scan_spec.ml";;

let MLDSA44_HINT_ORDER_STOP = prove
 (MLDSA44_HINT_ORDER_STOP_STMT,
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

let MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX = prove
 (MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  let shift = prove
   (`!v:byte. word_shl (word_zx v:int32) 2 = word(4*val v)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    SIMP_TAC[WORD_SHL_WORD;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH;MULT_SYM]) in
  let trace = MLDSA_SIGNING_TRACE_TAC in
  let word_branch =
    REWRITE_TAC[word_ule;relational2;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE `lo<=stop /\ stop<=80 ==> lo<4294967296 /\
       lo+1<4294967296 /\ stop<4294967296`] in
  let setup =
    SUBGOAL_THEN `(val(word stop:int32) <= val(word lo:int32) <=> lo=stop) /\
                  ((word(lo+1):int32) = word stop <=> lo+1=stop)` STRIP_ASSUME_TAC THENL
     [word_branch THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
    MLDSA_SIGNING_BRANCH_TAC in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(lo:num)=stop` THENL
   [META_EXISTS_TAC THEN GEN_TAC THEN setup THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;LT_REFL;ARITH_RULE `~(n+1<n)`] THEN
    REPEAT CONJ_TAC THEN TRY(trace THEN NO_TAC) THEN TRY DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    SUBGOAL_THEN `lo<stop /\ lo<80` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `lo+1<stop` THEN
    (SUBGOAL_THEN `(lo+1=stop <=> ~(lo+1<stop))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
    (META_EXISTS_TAC THEN GEN_TAC THEN setup THEN
    SUBGOAL_THEN `read(memory :> bytes8(word_add sig (word(2336+lo)))) s1 = (b:num->byte) lo /\
                  (!i. i<256 /\ ~(i=val(b lo)) ==>
                      read(memory :> bytes32(word_add h (word(4*i)))) s1 = word 0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `val((b:num->byte) lo)<256 /\ aligned 4 (word_add h (word(4*val(b lo))):int32)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MP_TAC(ISPEC `(b:num->byte) lo` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
      MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `(2047+lo)+289=2336+lo /\ lo+2047+289=2336+lo`]) THEN
    RISCV_VERBOSE_STEP_TAC exec "s3" THEN
    SUBGOAL_THEN `read A1 s3 = word_zx((b:num->byte) lo)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
        ARITH_RULE `(2047+lo)+289=2336+lo /\ 2047+(lo+289)=2336+lo /\ lo+2047+289=2336+lo`];
      DISCARD_OLDSTATE_TAC "s3"] THEN
    RV32_IMAGE_STEPS_TAC exec [4;5] THEN RULE_ASSUM_TAC(REWRITE_RULE[shift]) THEN
    RV32_IMAGE_STEPS_TAC exec (6--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;GSYM WORD_ADD_ASSOC]) THEN
    MLDSA_SIGNING_BRANCH_TAC THEN
    W(fun (asl,_) ->
      if exists (fun (_,th) -> concl th = `lo+1<stop`) asl
      then RV32_IMAGE_STEPS_TAC exec (10--14) else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;APPEND;
      ARITH_RULE `(lo+2047)+289=2336+lo /\ ((lo+2047)+289)+1=2336+(lo+1)`] THEN
    REPEAT CONJ_TAC THEN TRY
     (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i=val((b:num->byte) lo)` THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (trace THEN NO_TAC) THEN
    TRY (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
      REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;CONTAINED_MODULO_LMOD;MOD_MOD_REFL;MOD_ADD_MOD] THEN
      MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    (ABBREV_TAC `d = 4*val((b:num->byte) lo)` THEN
    SUBGOAL_THEN `d+4<=1024` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_ARITH_TAC;MONOTONE_MAYCHANGE_TAC]))]);;

let MLDSA44_HINT_INDEX_SPLIT = prove
 (MLDSA44_HINT_INDEX_SPLIT_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!k:num. lo<=k <=> lo+1<=k \/ k=lo)` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC;REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]]);;

let MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT = prove
 (MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT_STMT,
  let exec = MLDSA_HINT_COUNT44_EXEC in
  (* ARITH_RULE fails on some goals whose assumptions include the order    *)
  (* test ((!j. ...) <=> last=stop), a quantifier under an equivalence.     *)
  (* The arithmetic after that test therefore uses only the assumptions     *)
  (* without quantifiers.                                                   *)
  let arith =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (not o can (find_term (fun t -> is_forall t || is_exists t)) o concl))) THEN
    ARITH_TAC in
  let a = `word_add sig (word 2336):int32` in
  let indices = `\i. if i=val((b:num->byte) lo) then word 1 else word 0:int32` in
  let addresses = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `(lo+1)-1=lo`] in
  let loop = SPECL [a;`h:int32`;`pc:num`;`lo:num`;`lo+1`;`last:num`;`stop:num`;
                    `b:num->byte`;indices;`read events s1`] MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP in
  let good = `!j. lo<j /\ j<stop ==> val((b:num->byte)(j-1))<val(b j)` in
  let initial =
    REMOVE_THEN "first" (MP_TAC o SPEC `read events s0:(32 address_uarch_event)list`) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1" in
  let run_loop =
    MP_TAC loop THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL] THEN REPEAT CONJ_TAC THEN
      ((arith THEN NO_TAC) ORELSE
       (X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        USE_THEN "ordered_prefix" (MATCH_MP_TAC o SPEC `j:num`) THEN arith));
      ALL_TAC] THEN
    ASM_REWRITE_TAC addresses THEN RISCV_BIGSTEP_TAC exec "s2" in
  let bounds =
    SUBGOAL_THEN
      `memaccess_inbounds
          (ENUMERATEL (last-(lo+1))
            (\j. mldsa44_hint_index_events (word_add sig (word 2336)) h pc stop b ((lo+1)+j)))
          [word_add sig (word 2336),80] [h,1024]` ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA44_HINT_INDEX_BOUNDS THEN arith;ALL_TAC] in
  let bad n =
    let sn = mk_var("s" ^ string_of_int (n-1),`:riscvstate`) in
    let prev = `word_add (word_add sig (word 2336)) (word(last-1)):int32`
    and next = `word_add (word_add sig (word 2336)) (word last):int32` in
    MP_TAC(SPECL [`pc:num`;mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,sn);
      prev;next;`lo:num`;`last:num`;`(b:num->byte)(last-1)`;`(b:num->byte) last`]
      MLDSA_SIG_UNPACK_HINTS_44_ORDER_TEST) THEN
    ANTS_TAC THENL [arith;ALL_TAC] THEN
    ASM_REWRITE_TAC addresses THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
                  then ALL_TAC else ASM_SIMP_TAC[ARITH_RULE `(lo+1)-1=lo`]) in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC] THEN
    REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    W(fun (_,g) -> if fst(strip_comb g) = `memaccess_inbounds:(32 address_uarch_event)list->(int32#num)list->(int32#num)list->bool`
                  then DISCHARGE_MEMACCESS_INBOUNDS_TAC else ALL_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`sig:int32`;`h:int32`;`pc:num`;`lo:num`;`stop:num`;`b:num->byte`]
    MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX) THEN
  ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `head_events:(32 address_uarch_event)list` (LABEL_TAC "first")) THEN
  ASM_CASES_TAC `lo+1<stop` THENL
   [SUBGOAL_THEN `lo<stop /\ lo<80 /\ lo+1<80` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC];
    SUBGOAL_THEN good ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC `head_events:(32 address_uarch_event)list` THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN initial THEN finish THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `((?j. lo<=j /\ j<stop /\ val((b:num->byte) j)=i) <=> lo<stop /\ i=val(b lo))`
      ASSUME_TAC THENL
     [EQ_TAC THENL
       [DISCH_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `j:num=lo` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
        STRIP_TAC THEN EXISTS_TAC `lo:num` THEN ASM_REWRITE_TAC[LE_REFL;EQ_SYM_EQ]];
      ASM_SIMP_TAC[]]] THEN
  MP_TAC(SPECL [`lo:num`;`stop:num`;`b:num->byte`] MLDSA44_HINT_ORDER_STOP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `last:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ordered_prefix") (LABEL_TAC "first_error"))))) THEN
  SUBGOAL_THEN `((!j. lo<j /\ j<stop ==> val((b:num->byte)(j-1))<val(b j)) <=> last=stop)`
    ASSUME_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "all_ordered") THEN
      ASM_CASES_TAC `(last:num)=stop` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `lo<last /\ last<stop` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      USE_THEN "first_error" (fun bad ->
        USE_THEN "all_ordered" (fun full ->
          let yes = MP (SPEC `last:num` full)
            (CONJ (ASSUME `lo<last`) (ASSUME `last<stop`)) in
          CONTR_TAC (MP (NOT_ELIM (UNDISCH bad)) yes)));
      DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "ordered_prefix" ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(last:num)=stop` THENL
   [SUBGOAL_THEN `lo+1<last` ASSUME_TAC THENL [arith;ALL_TAC] THEN
    bounds THEN
    META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN initial THEN run_loop THEN finish THEN
    ASM_SIMP_TAC[MLDSA44_HINT_INDEX_SPLIT];
    SUBGOAL_THEN `last<stop /\ last<80 /\ last-1<80 /\ ~(val((b:num->byte)(last-1))<val(b last))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN arith;ALL_TAC] THEN
    ASM_CASES_TAC `lo+1<last` THENL
     [bounds THEN META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
      initial THEN run_loop THEN bad 3 THEN finish;
      SUBGOAL_THEN `last=lo+1` ASSUME_TAC THENL [arith;ALL_TAC] THEN
      META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN initial THEN bad 2 THEN finish]]);;
