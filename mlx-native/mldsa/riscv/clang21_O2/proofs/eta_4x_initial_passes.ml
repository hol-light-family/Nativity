(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_stream_spec.ml";;

(* The trace is chosen for the four lists D before quantifying over the
   SHAKE buffers. The registers used by the refill dispatcher contain
   counts and flags computed from those same lists. *)
let mldsa_rv32_eta_initial_passes level eta first exit passes =
  let num=mk_small_numeral and s=`s:riscvstate` and js=0--3 in
  let short=eta=2 in let len=if short then 136 else 272 and stride=if short then 160 else 288 in
  let extent=1216+3*stride+len in let addr p k=vsubst[p,`p:int32`;num k,`k:num`] `word_add p (word k):int32` in
  let out j=mk_comb(`a:num->int32`,num j) and buf j=mk_comb(`B:num->num`,num j) in
  let bits j=mk_comb(`D:num->bool list`,num j) in
  let b j=mk_comb(`mldsa_rv32_buffer_byte`,buf j) and source j=addr `sp:int32` (1216+stride*j) in
  let cnt j=vsubst[bits j,`d:bool list`] `mldsa_rv32_eta_count 0 d (LENGTH(d:bool list) DIV 2)` in
  let words j=vsubst[b j,`b:num->byte`;bits j,`d:bool list`;num eta,`eta:num`] `mldsa_rv32_eta_words eta 0 b (2*(LENGTH(d:bool list) DIV 2))` in
  let rd r v=mk_eq(list_mk_icomb "read" [r;s],v) in
  let counts=map2(fun r j->rd r (mk_icomb(`word:num->int32`,cnt j))) [`S8`;`S9`;`S10`;`S11`]js in
  let flags=map2(fun r j->rd r (vsubst[cnt j,`k:num`] `word(bitval(k<256)):int32`))
    [(if short then `T5` else `S4`);`T4`;`T3`] [0;1;2] in
  let inputs=(if short then map2(fun r j->rd r (out j))[`S4`;`S3`;`S2`][0;1;2]
    else [rd `S3` (out 0);rd `S2` (out 1);vsubst[out 2,`p:int32`] `read(memory :> bytes32(word_add sp (word 16))) s=p`]) @
    [vsubst[out 3,`p:int32`] `read(memory :> bytes32(word_add sp (word 20))) s=p`] in
  let outputs=map(fun j->vsubst[out j,`p:int32`;words j,`ws:int32 list`] `read(memory :> bytes(p,4*LENGTH ws)) s=num_of_wordlist(ws:int32 list)`)js in
  let wr=mk_list(map(fun j->mk_pair(out j,`1024`))js,`:int32#num`) in
  let ws=mk_list(map(fun j->vsubst[out j,`p:int32`] `memory :> bytes(p,1024)`)js,`:(riscvstate,num)component`) in
  let regs=mk_list([`PC`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`;`T0`;`T1`;`T2`;`T3`;`T4`;`S8`;`S9`;`S10`;`S11`]@
    (if short then [`T5`] else [`S4`]),`:(riscvstate,int32)component`) in
  let bind=vsubst[num eta,`eta:num`;num len,`len:num`;num stride,`stride:num`;num extent,`extent:num`;num first,`first:num`;num exit,`exit:num`;
    wr,`wr:(int32#num)list`;ws,`ws:((riscvstate,num)component)list`;regs,`regs:((riscvstate,int32)component)list`;
    mk_abs(s,list_mk_conj inputs),`inputs:riscvstate->bool`;mk_abs(s,list_mk_conj(counts@flags@outputs)),`results:riscvstate->bool`] in
  let body=bind `aligned 4 (word pc:int32) /\ aligned 4 (sp:int32) /\ (!j. j<4 ==> aligned 4 ((a:num->int32) j)) /\ PAIRWISE nonoverlapping (wr:(int32#num)list) /\
     ALLPAIRS nonoverlapping wr [sp,extent;word pc,libmldsa_size]` in
  let run=bind `(!j. j<4 ==> mld_rej_eta_declass eta 256 0 (mldsa_rv32_buffer_byte (B j)) len=D j) ==>
     ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+first) /\ read SP s=sp /\ read S1 s=word_add sp (word 1216) /\ inputs s /\
           (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+stride*j)),len)) s=B j) /\ read events s=e)
      (\s. read PC s=word(pc+exit) /\ results s /\ read events s=APPEND delta e /\ memaccess_inbounds delta [sp,extent] wr)
      (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt=list_mk_forall([`pc:num`;`sp:int32`;`a:num->int32`;`D:num->bool list`],
    mk_imp(body,mk_exists(`delta:(32 address_uarch_event)list`,list_mk_forall([`B:num->num`;`e:(32 address_uarch_event)list`],run)))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open four-lane eta statement" in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let sub j=WORD_RULE(vsubst[source j,`p:int32`;num(stride*j),`k:num`;source 0,`q:int32`] `word_sub p (word k):int32=q`) in
  let ar=map sub js @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0] in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_initial_passes_"^string_of_int level) (first,exit) in
  let local j=mk_var("p"^string_of_int j,`:int32`) in
  let call j n=MLDSA_SIGNING_CALL_TAC ~simps:ar exec (string_of_int j) [`pc:num`;`read events s`;local j;source j;buf j;`0`] n in
  let rec steps j from setups=match setups with []->ALL_TAC | m::tail->
    RV32_IMAGE_STEPS_TAC exec (from--(from+m-1)) THEN call j (from+m) THEN steps (j+1) (from+m+1) tail in
  prove(stmt,REPEAT GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(local j,out j)))js THEN REPEAT STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    CONV_TAC flat THEN REWRITE_TAC ar THEN STRIP_TAC THEN
    MAP_EVERY (fun j->LABEL_TAC (string_of_int j) (el j passes) THEN
      ASSUME_TAC(MATCH_MP (SPECL[num eta;`0`;b j;num len;bits j] MLDSA_ETA_COUNTER_FROM_BITS)
        (ASSUME(bind(vsubst[b j,`b:num->byte`;bits j,`bits:bool list`] `mld_rej_eta_declass eta 256 0 b len=bits`)))) THEN
      STRIP_ASSUME_TAC(SIMP_RULE[LE_0](SPECL[`0`;bits j;vsubst[bits j,`d:bool list`] `LENGTH(d:bool list) DIV 2`] MLDSA_ETA_COUNTER_BOUND)) THEN
      SUBGOAL_THEN(vsubst[words j,`l:int32 list`] `4*LENGTH(l:int32 list)<=1024`) ASSUME_TAC THENL [REWRITE_TAC[MLDSA_ETA_WORDS_LENGTH] THEN ARITH_TAC;ALL_TAC])js THEN
    MAP_EVERY (fun(j,k)->SUBGOAL_THEN(vsubst[local j,`p:int32`;local k,`q:int32`;words j,`l:int32 list`]
      `nonoverlapping (p,4*LENGTH(l:int32 list)) (q:int32,1024)`) ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC]) [(0,1);(0,2);(0,3);(1,2);(1,3);(2,3)] THEN
    ENSURES_INIT_TAC "s0" THEN steps 0 1 (if short then [6;9;8;8] else [7;11;9;9]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MESON[BITVAL_CLAUSES] `(if p then word 1 else word 0):int32=word(bitval p)`] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
