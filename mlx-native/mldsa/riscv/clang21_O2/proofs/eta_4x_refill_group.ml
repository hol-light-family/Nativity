(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_refill_lanes.ml";;

(* Four scans after a SHAKE refill. The trace is uniform for buffers
   with the same four acceptance lists, including already full lanes. *)
let mldsa_rv32_eta_refill_group level eta entry exit lanes =
  let short=eta=2 and js=0--3 and num=mk_small_numeral and s=`s:riscvstate` in
  let stride=if short then 160 else 288 in let extent=1216+3*stride+136 in
  let get f j=mk_comb(f,num j) in
  let out=get `a:num->int32` and before=get `c:num->num` and bits=get `D:num->bool list` and buf=get `B:num->num` in
  let p j=mk_var("p"^string_of_int j,`:int32`) and c j=mk_var("c"^string_of_int j,`:num`) in
  let rd r v=mk_eq(list_mk_icomb "read" [r;s],v) in
  let slot k v=mk_eq(vsubst[num k,`k:num`] `read(memory :> bytes32(word_add sp (word k))) s`,v) in
  let source j=vsubst[num(1216+stride*j),`k:num`] `word_add sp (word k):int32` in
  let flag c=vsubst[c,`k:num`] `word(bitval(k<256)):int32` in
  let ctrs f=map2(fun r j->rd r (mk_icomb(`word:num->int32`,f j)))[`S8`;`S9`;`S10`;`S11`]js in
  let after j=vsubst[before j,`off:num`;bits j,`ds:bool list`] `mldsa_rv32_eta_count off ds (LENGTH ds DIV 2)` in
  let words off j=vsubst[num eta,`eta:num`;off,`off:num`;buf j,`v:num`;bits j,`ds:bool list`]
    `mldsa_rv32_eta_words eta off (mldsa_rv32_buffer_byte v) (2*(LENGTH(ds:bool list) DIV 2))` in
  let dst p c=vsubst[p,`p:int32`;c,`off:num`] `word_add p (word(4*off)):int32` in
  let len c=vsubst[c,`off:num`] `4*(256-off)` in
  let region j=mk_pair(dst(out j)(before j),len(before j)) in
  let regions f=mk_list(map f js,`:int32#num`) in
  let fixed=map(fun(r,n)->rd r (mk_icomb(`word:num->int32`,num n))) (if short then
    [`S6`,15;`S7`,255;`S5`,205;`S1`,135] else [`S6`,8;`S7`,4;`S5`,143;`S1`,255;`S2`,135]) in
  let live=ctrs before @ fixed @ [rd `S4` (flag(before 0));slot 28 (flag(before 1));slot 24 (flag(before 3));slot 20 (out 3)] @
    (if short then [slot 12 (out 0);slot 16 (out 1);rd `S3` (out 2);rd `S2` (flag(before 2))]
     else [slot 8 (out 0);slot 12 (out 1);slot 16 (out 2);rd `S3` (flag(before 2))]) in
  let results=ctrs after @ (if short then [rd `S2` (out 2)] else []) @
    map2 rd [`A6`;`A7`;if short then `T0` else `A3`] (map source [1;2;3]) @
    map(fun j->vsubst[dst(out j)(before j),`p:int32`;words(before j)j,`ws:int32 list`]
      `read(memory :> bytes(p,4*LENGTH ws)) s=num_of_wordlist(ws:int32 list)`)js in
  let regs=[`PC`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`;`T0`;`T1`;`T3`;`T4`;`T5`;`S8`;`S9`;`S10`;`S11`] @
    (if short then [`T2`;`S2`] else []) in
  let ws=map(fun j->vsubst[dst(out j)(before j),`p:int32`;len(before j),`n:num`] `memory :> bytes(p,n)`)js in
  let bind=vsubst[num eta,`eta:num`;num stride,`stride:num`;num extent,`extent:num`;num entry,`entry:num`;num exit,`exit:num`;
    regions(fun j->mk_pair(out j,`1024`)),`rs:(int32#num)list`;regions region,`wr:(int32#num)list`;
    mk_list(ws,`:(riscvstate,num)component`),`ws:((riscvstate,num)component)list`;
    mk_list(regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`;
    mk_abs(s,list_mk_conj live),`live:riscvstate->bool`;mk_abs(s,list_mk_conj results),`result:riscvstate->bool`] in
  let pre=bind `aligned 4 (word pc:int32) /\ aligned 4 (sp:int32) /\
    (!j. j<4 ==> aligned 4 ((a:num->int32) j) /\ c j<=256) /\ PAIRWISE nonoverlapping (rs:(int32#num)list) /\
    ALLPAIRS nonoverlapping rs [sp,extent;word pc,libmldsa_size]` in
  let run=bind `(!j. j<4 ==> mld_rej_eta_declass eta 256 (c j) (mldsa_rv32_buffer_byte(B j)) 136=D j) ==>
    ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ live s /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+stride*j)),136)) s=B j) /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\ result s /\ read events s=APPEND delta e /\ memaccess_inbounds delta [sp,extent] wr)
     (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt=list_mk_forall([`pc:num`;`sp:int32`;`a:num->int32`;`c:num->num`;`D:num->bool list`],
    mk_imp(pre,mk_exists(`delta:(32 address_uarch_event)list`,list_mk_forall([`B:num->num`;`e:(32 address_uarch_event)list`],run)))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith ("open eta refill group: "^String.concat ", " (map string_of_term (frees stmt))) in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let prepare j=MP_TAC(SPECL[`pc:num`;`sp:int32`;p j;c j;bits j](el j lanes)) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(X_CHOOSE_THEN (mk_var("d"^string_of_int j,`:(32 address_uarch_event)list`)) (LABEL_TAC(string_of_int j))) in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_refill_group_"^string_of_int level) (entry,exit) in
  let call j=let st=mk_var("s"^string_of_int j,`:riscvstate`) in
    let extras=if j=0 then map p [1;2;3] @ [flag(c 1)] @ (if short then [flag(c 2)] else []) else [] in
    REMOVE_THEN (string_of_int j) (MP_TAC o SPECL ([buf j;list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st]]@extras)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(j+1)) in
  prove(stmt,REPEAT GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(p j,out j)) THEN ABBREV_TAC(mk_eq(c j,before j)))js THEN STRIP_TAC THEN
    MAP_EVERY prepare js THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC flat THEN STRIP_TAC THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(vsubst[c j,`off:num`;words(c j)j,`ws:int32 list`]
      `4*off+4*LENGTH(ws:int32 list)<=1024 /\ 4*off+4*(256-off)<=1024`) STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[MLDSA_ETA_WORDS_LENGTH] THEN ASM_ARITH_TAC;ALL_TAC])js THEN
    MAP_EVERY(fun(j,k)->SUBGOAL_THEN(vsubst[dst(p j)(c j),`u:int32`;dst(p k)(c k),`v:int32`;len(c k),`n:num`;words(c j)j,`ws:int32 list`]
      `nonoverlapping (u,4*LENGTH(ws:int32 list)) (v:int32,n)`) ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])
      [(0,1);(0,2);(0,3);(1,2);(1,3);(2,3)] THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY call js THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
