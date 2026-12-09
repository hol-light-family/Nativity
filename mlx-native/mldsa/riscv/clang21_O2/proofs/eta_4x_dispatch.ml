(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Both tests use only the four capped counters. The initial branch
   saves two output pointers and initializes the refill constants. *)
let mldsa_rv32_eta_dispatch level first entry refill finish =
  let short=level<>65 and num=mk_small_numeral and s=`s:riscvstate` in
  let cs=map(fun j->mk_var("c"^string_of_int j,`:num`))(0--3) in
  let pending c=mk_binop `(<):num->num->bool` c `256` in
  let missing=list_mk_disj(map pending cs) and rd r v=mk_eq(list_mk_icomb "read" [r;s],v) in
  let flag c=vsubst[c,`c:num`] `word(bitval(c<256)):int32` in
  let flags=map2 rd [(if short then `T5` else `S4`);`T4`;`T3`;`A1`] (map flag cs) in
  let ctrs=map2(fun r c->rd r (mk_icomb(`word:num->int32`,c))) [`S8`;`S9`;`S10`;`S11`]cs in
  let start=if short then 12 else 8 and stride=if short then 160 else 288 in
  let spaddr k=vsubst[num k,`k:num`] `word_add sp (word k):int32` in
  let slot k v=mk_eq(vsubst[spaddr k,`p:int32`] `read(memory :> bytes32 p) s`,v) in
  let pre,post,regs,extra,public,wr=if first then
    [rd `SP` `sp:int32`;rd (if short then `S4` else `S3`) `p:int32`;rd (if short then `S3` else `S2`) `q:int32`],
    [slot start `p:int32`;slot(start+4) `q:int32`] @
    map2 rd [`A6`;`A7`;(if short then `T0` else `A3`)] (map(fun j->spaddr(1216+stride*j))[1;2;3]) @
    [mk_imp(missing,list_mk_conj(last flags::map(fun(r,n)->rd r (mk_icomb(`word:num->int32`,num n))) (if short then
      [`S6`,15;`S7`,255;`S5`,205;`S1`,135] else [`S6`,8;`S7`,4;`S5`,143;`S1`,255;`S2`,135])))],
    [`PC`;`A0`;`A1`;`A6`;`A7`;`S6`;`S7`;`S5`;`S1`] @ (if short then [`T0`] else [`A3`;`S2`]),
    `aligned 4 sp /\ nonoverlapping (sp:int32,32) (word pc,libmldsa_size)`,[`sp:int32`;`p:int32`;`q:int32`],
    mk_list([mk_pair(spaddr start,`8`)],`:int32#num`)
    else [],flags,[`PC`;`A0`;`A1`;`T3`;`T4`;if short then `T5` else `S4`],`T`,[],`[]:(int32#num)list` in
  let writes=mk_icomb(`MAYCHANGE:((riscvstate,int32)component)list->riscvstate->riscvstate->bool`,mk_list(regs,`:(riscvstate,int32)component`)) in
  let frame=if first then vsubst[spaddr start,`p:int32`;writes,`rw:riscvstate->riscvstate->bool`]
    `(rw:riscvstate->riscvstate->bool) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(p,8)]` else vsubst[writes,`rw:riscvstate->riscvstate->bool`] `(rw:riscvstate->riscvstate->bool) ,, MAYCHANGE [events]` in
  let stmt=list_mk_forall(`pc:num`::public@cs,vsubst[num entry,`entry:num`;num refill,`refill:num`;num finish,`finish:num`;
    missing,`missing:bool`;mk_abs(s,list_mk_conj(pre@ctrs)),`live:riscvstate->bool`;mk_abs(s,list_mk_conj post),`post:riscvstate->bool`;
    frame,`frame:riscvstate->riscvstate->bool`;extra,`extra:bool`;wr,`wr:(int32#num)list`]
    `aligned 4 (word pc:int32) /\ extra /\ c0<=256 /\ c1<=256 /\ c2<=256 /\ c3<=256 ==>
      ?delta. !e. ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s=word(pc+entry) /\ live s /\ read events s=e)
       (\s. read PC s=(if missing then word(pc+refill) else word(pc+finish)) /\ post s /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [] wr) frame`) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta dispatch" in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_test_"^string_of_int entry) (entry,if first then refill else finish) in
  let bit=MESON[BITVAL_CLAUSES] `(if p then word 1 else word 0):int32=word(bitval p)` in
  let decide j path=
    let n=if first then el j [7;8;10;12]+(if short then 0 else 1)+(if path then (if short then 5 else 6) else 0) else 6+j in
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN GEN_TAC THEN BETA_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[bit;BITVAL_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let rec split j=ASM_CASES_TAC(pending(el j cs)) THENL [decide j true;(if j=3 then decide j false else split(j+1))] in
  prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN MAP_EVERY(fun c->
    SUBGOAL_THEN(vsubst[c,`n:num`] `val(word n:int32)=n`) ASSUME_TAC THENL
      [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;ALL_TAC])cs THEN
    ASSUME_TAC(ARITH_RULE `255<c3 <=> ~(c3<256)`) THEN split 0);;
