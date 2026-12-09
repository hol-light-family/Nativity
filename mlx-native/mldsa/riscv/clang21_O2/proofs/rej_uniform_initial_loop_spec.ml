(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_buffer_spec.ml";;

let mldsa_rv32_uniform_initial_iter = new_definition
 `mldsa_rv32_uniform_initial_iter head pc (a:int32) (src:int32) b i =
    let ip = \n. word(pc+(head+n)):int32 in
    let p = word_add src (word(3*i)) in
    let k = LENGTH(mld_rej_uniform_list b i) in
    let k' = LENGTH(mld_rej_uniform_list b (i+1)) in
    let value = mld_rej_uniform_cand b i in
    let read3 = [EventLoad(word_add p (word 2),1);EventLoad(p,1);EventLoad(word_add p (word 1),1)] in
    let accepted = if val value<8380417
      then [EventStore(word_add a (word(4*k)),4);EventJump(ip 44,ip 48,F)]
      else [EventJump(ip 44,ip 64,T)] in
    let backedge = if i+1<280 then
      [EventJump(ip 72,(if k'<256 then ip 0 else ip 76),(k'<256));EventJump(ip 68,ip 72,F)]
      else [EventJump(ip 68,ip 76,T)] in
    APPEND backedge (APPEND accepted read3)`;;

(* The first buffer always contains 280 candidates. Stop when 256
   coefficients have been accepted or the last candidate is consumed.
   The scalar sampler and lane zero have this exact loop shape. *)
let mldsa_rv32_uniform_initial_loop head rbase rone rtwo ctr rout cand =
  let num = mk_small_numeral in
  let rl = mk_list([`PC`;`A0`;`A4`;`A5`;`A6`;ctr],`:(riscvstate,int32)component`) in
  let bind = vsubst[num head,`head:num`;num(head+76),`leave:num`;rl,`regs:((riscvstate,int32)component)list`;
    rbase,`rbase:(riscvstate,int32)component`;rone,`rone:(riscvstate,int32)component`;rtwo,`rtwo:(riscvstate,int32)component`;
    ctr,`ctr:(riscvstate,int32)component`;rout,`rout:(riscvstate,int32)component`] in
  let inv = bind
   `\i s:riscvstate. read A0 s = word(3*i) /\ read ctr s = (word(LENGTH(mld_rej_uniform_list b i)):int32) /\
      read rbase s = src /\ read rone s = word_add src (word 1) /\ read rtwo s = word_add src (word 2) /\
      read rout s = a /\ read A1 s = word 8380416 /\ read A2 s = word 837 /\ read A3 s = word 256 /\
      read(memory :> bytes(src,840)) s = B /\
      read(memory :> bytes(a,4*LENGTH(mld_rej_uniform_list b i))) s = num_of_wordlist(mld_rej_uniform_list b i) /\
      read events s = APPEND (ENUMERATEL i (mldsa_rv32_uniform_initial_iter head pc a src b)) e /\
      memaccess_inbounds (ENUMERATEL i (mldsa_rv32_uniform_initial_iter head pc a src b)) [src,840] [a,1024]` in
  let stmt = bind
   `!e pc a src B. aligned 4 (word pc:int32) /\ aligned 4 a /\ nonoverlapping (a,1024) (word pc,libmldsa_size) /\
      nonoverlapping (a,1024) (src,840) ==>
      let b = mldsa_rv32_buffer_byte B in let g = mld_rej_uniform_groups 256 0 b 840 in
      ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+head) /\ read A0 s = word 0 /\ read ctr s = (word 0:int32) /\
            read rbase s = src /\ read rone s = word_add src (word 1) /\ read rtwo s = word_add src (word 2) /\
            read rout s = a /\ read A1 s = word 8380416 /\ read A2 s = word 837 /\ read A3 s = word 256 /\
            read(memory :> bytes(src,840)) s = B /\ read events s = e)
       (\s. read PC s = word(pc+leave) /\ read ctr s = (word(mld_rej_uniform_ctr 256 0 b 840):int32) /\
            read(memory :> bytes(a,4*LENGTH(mld_rej_uniform_list b g))) s = num_of_wordlist(mld_rej_uniform_list b g) /\
            read events s = APPEND (ENUMERATEL g (mldsa_rv32_uniform_initial_iter head pc a src b)) e /\
            memaccess_inbounds (ENUMERATEL g (mldsa_rv32_uniform_initial_iter head pc a src b)) [src,840] [a,1024])
       (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_uniform_pass_" ^ string_of_int head) (head,head+76) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open rejection loop" in
  let k = `LENGTH(mld_rej_uniform_list b i)` in
  let p = `word_add src (word(3*i)):int32` in
  let dst = `word_add a (word(4*LENGTH(mld_rej_uniform_list b i))):int32` in
  let addr = WORD_RULE `word_add (word_add p (word j)) (word(3*i)):int32 = word_add (word_add p (word(3*i))) (word j)` in
  let incr = prove(`word_add (word(3*i)) (word 3):int32 = word(3*(i+1))`,REWRITE_TAC[GSYM WORD_ADD;ARITH_RULE `3*(i+1)=3*i+3`]) in
  let bounds = SPECL [`256`;`0`;`b:num->byte`;`840`;`g:num`] MLD_REJ_UNIFORM_GROUPS in
  let next = SPECL [`256`;`0`;`b:num->byte`;`840`;`g:num`;`i:num`] MLD_REJ_UNIFORM_GROUPS_NEXT in
  let norm = CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE[ADD_CLAUSES] in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    MAP_EVERY ABBREV_TAC [`b=mldsa_rv32_buffer_byte B`;`g=mld_rej_uniform_groups 256 0 b 840`] THEN
    MP_TAC(norm bounds) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
    ENSURES_WHILE_UP2_TAC `g:num` (bind `pc+head:num`) (bind `pc+leave:num`) inv THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`256`;`0`;`b:num->byte`;`840`] MLD_REJ_UNIFORM_GROUPS_POS) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[mld_rej_uniform_list;list_of_seq;FILTER;LENGTH;num_of_wordlist;MULT_CLAUSES;ENUMERATEL;APPEND;
        READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;memaccess_inbounds_def;ALL] THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `i<280 /\ LENGTH(mld_rej_uniform_list b i)<256` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[];ALL_TAC] THEN
      MP_TAC(norm next) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `3*i+2<840 /\ 4*LENGTH(mld_rej_uniform_list b i)+4<=1024` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `LENGTH(mld_rej_uniform_list b (i+1))<=256` ASSUME_TAC THENL
       [REWRITE_TAC[MLDSA_UNIFORM_COUNTER_STEP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `val(word(LENGTH(mld_rej_uniform_list b (i+1))):int32) = LENGTH(mld_rej_uniform_list b (i+1)) /\
            val(word(3*(i+1)):int32)=3*(i+1) /\ (837<3*(i+1) <=> ~(i+1<280))`
       STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<280 ==> 3*(i+1)<4294967296`;ARITH_RULE `n<=256 ==> n<4294967296`] THEN ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `nonoverlapping (a:int32,4*LENGTH(mld_rej_uniform_list b i)) (word_add a (word(4*LENGTH(mld_rej_uniform_list b i))),4)`
         ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN
      MP_TAC(SPECL [`s3:riscvstate`;`src:int32`;`840`;`B:num`;`b:num->byte`;`i:num`] MLDSA_UNIFORM_BUFFER_BYTES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN LABEL_TAC "candidate" cand THEN
      ABBREV_TAC(vsubst[dst,`p:int32`] `old=read(memory :> bytes32 p) (s3:riscvstate)`) THEN
      MLDSA_SIGNING_CALL_TAC ~simps:[LET_DEF;LET_END_DEF] exec "candidate"
        [`pc:num`;`read events s`;p;`a:int32`;k;`b:num->byte`;`i:num`;`old:int32`] 4 THEN
      W(fun (_,w) -> if is_conj w || is_eq w then REWRITE_TAC[addr] THEN ASM_REWRITE_TAC[] else ALL_TAC) THEN
      SUBGOAL_THEN (bind `read ctr (s4:riscvstate) = word(LENGTH(mld_rej_uniform_list b (i+1))):int32`) ASSUME_TAC THENL
       [REWRITE_TAC[MLDSA_UNIFORM_COUNTER_STEP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `read(memory :> bytes(a,4*LENGTH(mld_rej_uniform_list b (i+1)))) s4 =
           num_of_wordlist(mld_rej_uniform_list b (i+1))` ASSUME_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_UNIFORM_BUFFER_EXTEND) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if concl th=bind `read ctr (s4:riscvstate) = word(LENGTH(mld_rej_uniform_list b (i+1))):int32` then
        DISCARD_ASSUMPTIONS_TAC(fun old -> is_eq(concl old) && lhs(concl old)=lhs(concl th)) THEN ASSUME_TAC th
        else failwith "next counter") THEN
      ASSUME_TAC incr THEN ASM_CASES_TAC `i+1<280` THENL
       [ASM_CASES_TAC `LENGTH(mld_rej_uniform_list b (i+1))<256` THEN RV32_IMAGE_STEPS_TAC exec [5;6;7];
        RV32_IMAGE_STEPS_TAC exec [5;6]] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[incr;ENUMERATEL_ADD1;mldsa_rv32_uniform_initial_iter;
        LET_DEF;LET_END_DEF;GSYM ADD_ASSOC;ADD_CLAUSES;APPEND;GSYM APPEND_ASSOC] THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
      ASM_CASES_TAC `val(mld_rej_uniform_cand b i)<8380417` THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      MP_TAC(SPECL [`b:num->byte`;`840`;`g:num`] MLDSA_UNIFORM_LAST_COUNTER) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])]);;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_0  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_initial_loop 0x7490
  `S1` `A7` `S9` `S10` `S3` MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_0);;

let MLDSA_UNIFORM_SCALAR_INITIAL_BUFFER  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_initial_loop 0x7288
  `S5` `S3` `S2` `S4` `S1` MLDSA_POLY_UNIFORM_INITIAL_CANDIDATE);;
