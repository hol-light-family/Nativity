(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_order_spec.ml";;

let mldsa65_hint_index_events = new_definition
 `mldsa65_hint_index_events (a:int32) h pc stop (b:num->byte) j =
    [EventJump(word(pc+0xc4e0),word(pc+(if (j:num)+1=stop then 0xc478 else 0xc4e4)),(j+1=stop));
     EventStore(word_add h (word(4*val(b j))),4);
     EventJump(word(pc+0xc4f0),word(pc+0xc4c8),T);
     EventLoad(word_add a (word(j-1)),1);
     EventJump(word(pc+0xc4e8),word(pc+0xc4ec),F);
     EventLoad(word_add a (word j),1)]`;;

let mldsa87_hint_index_events = new_definition
 `mldsa87_hint_index_events (a:int32) h pc stop (b:num->byte) j =
    [EventJump(word(pc+0x10924),word(pc+(if (j:num)+1=stop then 0x108b4 else 0x10928)),(j+1=stop));
     EventStore(word_add h (word(4*val(b j))),4);
     EventJump(word(pc+0x10934),word(pc+0x1090c),T);
     EventLoad(word_add a (word(j-1)),1);
     EventJump(word(pc+0x1092c),word(pc+0x10930),F);
     EventLoad(word_add a (word j),1)]`;;

let MLDSA_HINT_INDEX_PREFIX_65_87_STMT =
 `!first j b x i. first<=j ==>
     (if i=val((b:num->byte) j) then word 1 else
        if ?k. first<=k /\ k<j /\ val(b k)=i then word 1 else x i):int32 =
      (if ?k. first<=k /\ k<j+1 /\ val(b k)=i then word 1 else x i)`;;

let MLDSA_HINT_INDEX_PREFIX_65_87 = assume_spec MLDSA_HINT_INDEX_PREFIX_65_87_STMT;;

let mldsa_hint_order_loop mc (entry_pc,end_pc) omega test_pc done_pc
    events_def order_test index_store =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    (find ((=) mc o lhand o concl) (definitions())) (entry_pc,end_pc) in
  let event_fn = fst(strip_comb(lhs(concl(SPEC_ALL events_def)))) in
  let at = vsubst [mk_small_numeral omega,`omega:num`;
    mk_small_numeral test_pc,`testpc:num`;mk_small_numeral done_pc,`donepc:num`;
    event_fn,`evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list`] in
  let bounds = prove
 (at `!n a h pc stop b first. 0<first /\ first+n<=omega ==>
    memaccess_inbounds
      (ENUMERATEL n (\j. (evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list) a h pc stop b (first+j))) [a,omega] [h,1024]`,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `val((b:num->byte) (first+n))<256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `(b:num->byte) (first+n)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
    REWRITE_TAC[events_def] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
    REWRITE_TAC[VAL_WORD_ADD;VAL_WORD;CONTAINED_MODULO_LMOD;MOD_MOD_REFL;MOD_ADD_MOD] THEN
    MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in

(* Process a nonempty prefix of the remaining indices. A shorter prefix
   leaves the machine at the comparison of the first unprocessed index. *)
  let stmt = at
 `!a h pc lo first last stop (b:num->byte) (x:num->int32) e.
    lo<first /\ first<last /\ last<=stop /\ stop<=omega /\ aligned 4 h /\
    nonoverlapping (h,1024) (word pc,libmldsa_size) /\ nonoverlapping (h,1024) (a,omega) /\
    (!j. first<=j /\ j<last ==> val(b(j-1))<val(b j))
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+testpc) /\
           read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read A0 s = word 1 /\ read A1 s = word first /\
           read A2 s = word_add a (word(first-1)) /\ read A3 s = word_add a (word first) /\
           (!j. j<omega ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+(if (last:num)=stop then donepc else testpc)) /\
           read A0 s = word 1 /\ read A1 s = word last /\
           read A2 s = word_add a (word(last-1)) /\ read A3 s = word_add a (word last) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?k. first<=k /\ k<last /\ val(b k)=i then word 1 else x i)) /\
           read events s = APPEND
             (ENUMERATEL (last-first) (\j. (evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list) a h pc stop b (first+j))) e)
      (MAYCHANGE [PC;A1;A2;A3;A4;A5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])` in

  let loop = prove
 (stmt,
  let address = prove
   (`!a:int32 j. 0<j ==> word_add (word_add a (word(j-1))) (word 1) = word_add a (word j)`,
    SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `0<j ==> j-1+1=j`]) in
  let entry =
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[SUB_REFL;ENUMERATEL;APPEND;ARITH_RULE `~((first:num)<=k /\ k<first /\ p)`] in
  let finish =
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] in
  let prev = `word_add a (word(j-1)):int32` and next = `word_add a (word j):int32` in
  let partial = `\i. if ?k. first<=k /\ k<j /\ val((b:num->byte) k)=i then word 1 else (x:num->int32) i` in
  let body =
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN (at `(lo:num)<j /\ j<stop /\ j<omega /\ j-1<omega /\ 0<j`)
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `val((b:num->byte)(j-1))<val(b j)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `val((b:num->byte) j)<256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `(b:num->byte) j` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`;`read events s0:(32 address_uarch_event)list`;prev;next;
      `lo:num`;`j:num`;`(b:num->byte)(j-1)`;`(b:num->byte) j`] order_test) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
                   then ALL_TAC else ASM_SIMP_TAC[]) THEN
    MP_TAC(SPECL [`pc:num`;`read events s1:(32 address_uarch_event)list`;`h:int32`;
      prev;next;`(b:num->byte) j`;`j:num`;`stop:num`;partial] index_store) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
                   then ALL_TAC else ASM_SIMP_TAC[]) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[events_def;address;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      ARITH_RULE `(j+1)-1=j`;
      ARITH_RULE `first<=j ==> (j+1)-first = (j-first)+1 /\ first+(j-first)=j`;
      ENUMERATEL_ADD1;GSYM APPEND_ASSOC;APPEND;MLDSA_HINT_INDEX_PREFIX_65_87] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_CASES_TAC `(j:num)+1=stop` THEN ASM_CASES_TAC `j+1<last` THEN
        ASM_CASES_TAC `(last:num)=stop` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY(X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[MLDSA_HINT_INDEX_PREFIX_65_87] THEN NO_TAC) THEN
    ABBREV_TAC `d = 4*val((b:num->byte) j)` THEN
    SUBGOAL_THEN `d+4<=1024` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_ARITH_TAC;MONOTONE_MAYCHANGE_TAC] in
  let inv = at `\j s. read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read A0 s = word 1 /\ read A1 s = word j /\
           read A2 s = word_add a (word(j-1)) /\ read A3 s = word_add a (word j) /\
           (!k. k<omega ==> read(memory :> bytes8(word_add a (word k))) s = b k) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?k. first<=k /\ k<j /\ val(b k)=i then word 1 else x i)) /\
           read events s = APPEND
             (ENUMERATEL (j-first) (\k. (evs:int32->int32->num->num->(num->byte)->num->(32 address_uarch_event)list) a h pc stop b (first+k))) e` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_AUP2_TAC `first:num` `last:num` (at `(pc:num)+testpc`)
    (at `(pc:num)+(if (last:num)=stop then donepc else testpc)`) inv THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC;entry;body;finish]) in
  bounds,stmt,loop;;

let MLDSA65_HINT_INDEX_BOUNDS,MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP_STMT,MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP  = assuming_proofs (fun () ->
  mldsa_hint_order_loop `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 0xc4e4 0xc478 mldsa65_hint_index_events
    MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST MLDSA_SIG_UNPACK_HINTS_65_INDEX_STORE);;

let MLDSA87_HINT_INDEX_BOUNDS,MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP_STMT,MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP  = assuming_proofs (fun () ->
  mldsa_hint_order_loop `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 0x10928 0x108b4 mldsa87_hint_index_events
    MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST MLDSA_SIG_UNPACK_HINTS_87_INDEX_STORE);;
