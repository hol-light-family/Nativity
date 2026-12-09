(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_loop_spec.ml";;

let MLDSA_HINT_ORDER_STOP_65_87_STMT =
 `!lo stop (b:num->byte). lo<stop ==>
    ?last. lo<last /\ last<=stop /\
           (!j. lo<j /\ j<last ==> val(b(j-1))<val(b j)) /\
           (last<stop ==> ~(val(b(last-1))<val(b last)))`;;

let MLDSA_HINT_ORDER_STOP_65_87 = assume_spec MLDSA_HINT_ORDER_STOP_65_87_STMT;;

let MLDSA_HINT_INDEX_SPLIT_65_87_STMT =
 `!lo stop b (x:num->int32) i. lo<stop ==>
    (if ?k. lo+1<=k /\ k<stop /\ val((b:num->byte) k)=i then word 1 else
         if i=val(b lo) then word 1 else x i) =
    (if ?k. lo<=k /\ k<stop /\ val(b k)=i then word 1 else x i)`;;

let MLDSA_HINT_INDEX_SPLIT_65_87 = assume_spec MLDSA_HINT_INDEX_SPLIT_65_87_STMT;;

let mldsa_sig_unpack_hints_scan mc (entry_pc,end_pc) omega hint_base s5off
    scan_pc test_pc done_pc reject_pc setup_end events_def loop_th index_bounds order_test =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    (find ((=) mc o lhand o concl) (definitions())) (entry_pc,end_pc) in
  let n = mk_small_numeral in
  let at = vsubst [n omega,`omega:num`; n hint_base,`hintbase:num`; n s5off,`s5off:num`;
    n (hint_base-s5off),`disp:num`; n scan_pc,`scanpc:num`; n test_pc,`testpc:num`;
    n done_pc,`donepc:num`; n reject_pc,`rejectpc:num`;
    fst(strip_comb(lhs(concl(SPEC_ALL events_def)))),
    `evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list`] in

(* The first index is special. The function stores it without comparing it
   with the last index of the preceding row. *)
  let first_stmt =
 (at `!sig h pc lo stop b.
    lo<=stop /\ stop<=omega /\ aligned 4 h /\
    ALL (nonoverlapping (h,1024)) [word pc,libmldsa_size;word_add sig (word hintbase),omega]
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+scanpc) /\
           read S0 s = sig /\ read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read S5 s = word_add sig (word s5off) /\
           (!j. j<omega ==> read(memory :> bytes8(word_add sig (word(hintbase+j)))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = e)
      (\s. read PC s = word(pc+(if lo+1<stop then testpc else donepc)) /\
           (lo+1<stop ==> read A0 s = word 1 /\ read A1 s = word(lo+1) /\
            read A2 s = word_add sig (word(hintbase+lo)) /\ read A3 s = word_add sig (word(hintbase+(lo+1)))) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
                       (if lo<stop /\ i=val(b lo) then word 1 else word 0)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sig (word hintbase),omega] [h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;S5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])`) in

  let first_index = prove
 (first_stmt,
  let shift = prove
   (`!v:byte. word_shl (word_zx v:int32) 2 = word(4*val v)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    SIMP_TAC[WORD_SHL_WORD;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH;MULT_SYM]) in
  let trace = MLDSA_SIGNING_TRACE_TAC in
  let word_branch =
    REWRITE_TAC[word_ule;relational2;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `(lo:num)<=stop /\ stop<=omega ==> lo<4294967296 /\
       lo+1<4294967296 /\ stop<4294967296`)] in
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
    SUBGOAL_THEN (at `(lo:num)<stop /\ lo<omega`) STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `lo+1<stop` THEN
    (SUBGOAL_THEN `(lo+1=stop <=> ~(lo+1<stop))` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
    (META_EXISTS_TAC THEN GEN_TAC THEN setup THEN
    SUBGOAL_THEN (at `read(memory :> bytes8(word_add sig (word(hintbase+lo)))) s1 = (b:num->byte) lo /\
                  (!i. i<256 /\ ~(i=val(b lo)) ==>
                      read(memory :> bytes32(word_add h (word(4*i)))) s1 = word 0)`) STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `val((b:num->byte) lo)<256 /\ aligned 4 (word_add h (word(4*val(b lo))):int32)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MP_TAC(ISPEC `(b:num->byte) lo` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
      MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE (at `((s5off:num)+lo)+disp=hintbase+lo /\ lo+s5off+disp=hintbase+lo`)]) THEN
    RISCV_VERBOSE_STEP_TAC exec "s3" THEN
    SUBGOAL_THEN `read A1 s3 = word_zx((b:num->byte) lo)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
        ARITH_RULE (at `((s5off:num)+lo)+disp=hintbase+lo /\ s5off+(lo+disp)=hintbase+lo /\ lo+s5off+disp=hintbase+lo`)];
      DISCARD_OLDSTATE_TAC "s3"] THEN
    RV32_IMAGE_STEPS_TAC exec [4;5] THEN RULE_ASSUM_TAC(REWRITE_RULE[shift]) THEN
    RV32_IMAGE_STEPS_TAC exec (6--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD;GSYM WORD_ADD_ASSOC]) THEN
    MLDSA_SIGNING_BRANCH_TAC THEN
    W(fun (asl,_) ->
      if exists (fun (_,th) -> concl th = `lo+1<stop`) asl
      then RV32_IMAGE_STEPS_TAC exec (10--setup_end) else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;APPEND;
      ARITH_RULE (at `((lo:num)+s5off)+disp=hintbase+lo /\ ((lo+s5off)+disp)+1=hintbase+(lo+1) /\
                 lo+hintbase=hintbase+lo /\ (lo+hintbase)+1=hintbase+(lo+1) /\ (hintbase+lo)+1=hintbase+(lo+1)`)] THEN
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
     [EXPAND_TAC "d" THEN ASM_ARITH_TAC;MONOTONE_MAYCHANGE_TAC]))]) in

  let result = prove
 ((at `!sig h pc lo stop (b:num->byte).
    lo<=stop /\ stop<=omega /\ aligned 4 h /\
    ALL (nonoverlapping (h,1024)) [word pc,libmldsa_size;word_add sig (word hintbase),omega]
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+scanpc) /\ read S0 s = sig /\ read S2 s = h /\
           read S3 s = word stop /\ read S4 s = word lo /\ read S5 s = word_add sig (word s5off) /\
           (!j. j<omega ==> read(memory :> bytes8(word_add sig (word(hintbase+j)))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = e)
      (\s. let ok = !j. lo<j /\ j<stop ==> val(b(j-1))<val(b j) in
           read PC s = word(pc+(if ok then donepc else rejectpc)) /\
           (ok ==> !i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?j. lo<=j /\ j<stop /\ val(b j)=i then word 1 else word 0)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sig (word hintbase),omega] [h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;S5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])`),
  (* ARITH_RULE fails on some goals whose assumptions include the order    *)
  (* test ((!j. ...) <=> last=stop), a quantifier under an equivalence.     *)
  (* The arithmetic after that test therefore uses only the assumptions     *)
  (* without quantifiers.                                                   *)
  let arith =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (not o can (find_term (fun t -> is_forall t || is_exists t)) o concl))) THEN
    ARITH_TAC in
  let a = (at `word_add sig (word hintbase):int32`) in
  let indices = `\i. if i=val((b:num->byte) lo) then word 1 else word 0:int32` in
  let addresses = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `(lo+1)-1=lo`] in
  let loop = SPECL [a;`h:int32`;`pc:num`;`lo:num`;`lo+1`;`last:num`;`stop:num`;
                    `b:num->byte`;indices;`read events s1`] loop_th in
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
      (at `memaccess_inbounds
          (ENUMERATEL (last-(lo+1))
            (\j. (evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list) (word_add sig (word hintbase)) h pc stop b ((lo+1)+j)))
          [word_add sig (word hintbase),omega] [h,1024]`) ASSUME_TAC THENL
     [MATCH_MP_TAC index_bounds THEN arith;ALL_TAC] in
  let bad n =
    let sn = mk_var("s" ^ string_of_int (n-1),`:riscvstate`) in
    let prev = (at `word_add (word_add sig (word hintbase)) (word(last-1)):int32`)
    and next = (at `word_add (word_add sig (word hintbase)) (word last):int32`) in
    MP_TAC(SPECL [`pc:num`;mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,sn);
      prev;next;`lo:num`;`last:num`;`(b:num->byte)(last-1)`;`(b:num->byte) last`]
      order_test) THEN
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
    first_index) THEN
  ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `head_events:(32 address_uarch_event)list` (LABEL_TAC "first")) THEN
  ASM_CASES_TAC `lo+1<stop` THENL
   [SUBGOAL_THEN (at `(lo:num)<stop /\ lo<omega /\ lo+1<omega`) STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC];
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
  MP_TAC(SPECL [`lo:num`;`stop:num`;`b:num->byte`] MLDSA_HINT_ORDER_STOP_65_87) THEN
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
    ASM_SIMP_TAC[MLDSA_HINT_INDEX_SPLIT_65_87];
    SUBGOAL_THEN (at `last<stop /\ last<omega /\ last-1<omega /\ ~(val((b:num->byte)(last-1))<val(b last))`)
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN arith;ALL_TAC] THEN
    ASM_CASES_TAC `lo+1<last` THENL
     [bounds THEN META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
      initial THEN run_loop THEN bad 3 THEN finish;
      SUBGOAL_THEN `last=lo+1` ASSUME_TAC THENL [arith;ALL_TAC] THEN
      META_EXISTS_TAC THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN initial THEN bad 2 THEN finish]]) in
  first_stmt,first_index,result;;

let MLDSA_SIG_UNPACK_HINTS_65_FIRST_INDEX_STMT,MLDSA_SIG_UNPACK_HINTS_65_FIRST_INDEX,
    MLDSA_SIG_UNPACK_HINTS_65_INDEX_RESULT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_scan `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 3248 2047 0xc454 0xc4e4 0xc478 0xc4f4 14
    mldsa65_hint_index_events MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP
    MLDSA65_HINT_INDEX_BOUNDS MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST);;

let MLDSA_SIG_UNPACK_HINTS_87_FIRST_INDEX_STMT,MLDSA_SIG_UNPACK_HINTS_87_FIRST_INDEX,
    MLDSA_SIG_UNPACK_HINTS_87_INDEX_RESULT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_scan `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 4544 4096 0x10890 0x10928 0x108b4 0x10938 15
    mldsa87_hint_index_events MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP
    MLDSA87_HINT_INDEX_BOUNDS MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST);;
