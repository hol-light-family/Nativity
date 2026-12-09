(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Both tests branch back when any lane still has fewer than 256
   coefficients. In the first test only the last comparison is inverted.
   It branches past the refill when lane three exceeds 255. *)
let mldsa_rv32_uniform_dispatch first =
  let num=mk_small_numeral and s=`s:riscvstate` in
  let cs=map(fun i->mk_var("c"^string_of_int i,`:num`)) (0--3) in
  let pending c=mk_binop `(<):num->num->bool` c `256` in
  let guard=list_mk_disj(map pending cs) in
  let ctrs=map2(fun r c->mk_eq(list_mk_icomb "read" [r;s],mk_icomb(`word:num->int32`,c)))
    [`S10`;`S11`;`S6`;`S7`] cs in
  let flags=map2(fun r c->mk_eq(list_mk_icomb "read" [r;s],vsubst[c,`c:num`] `word(bitval(c<256)):int32`))
    [`S1`;`S8`;`S4`;`A2`] cs in
  let pre,post,frame,reads,writes,public=if first then
    `read SP s=sp /\ read S3 s=a /\ read(memory :> bytes32(word_add sp (word 56))) s=word_add sp (word 3456)`,
    vsubst[guard,`missing:bool`;last flags,`flag:bool`]
      `read S5 s=word 256 /\ read(memory :> bytes32(word_add sp (word 40))) s=a /\
        (missing ==> read S2 s=word 8380416 /\ read S3 s=word 165 /\ flag /\
          read(memory :> bytes32(word_add sp (word 32))) s=word_add sp (word 3457) /\
          read(memory :> bytes32(word_add sp (word 36))) s=word_add sp (word 3458))`,
    `MAYCHANGE [PC;A0;A1;A2;S5;S2;S3] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 32),12)]`,
    `[word_add sp (word 56):int32,4]`,`[word_add sp (word 32):int32,12]`,[`sp:int32`;`a:int32`]
    else `read S5 s=word 256`,list_mk_conj flags,`MAYCHANGE [PC;S1;S8;S4;A2] ,, MAYCHANGE [events]`,
         `[]:(int32#num)list`,`[]:(int32#num)list`,[] in
  let extra = if first then `aligned 4 sp /\ nonoverlapping (sp:int32,64) (word pc,libmldsa_size)` else `T` in
  let entry=if first then 0x7618 else 0x7810 in
  let bind=vsubst[guard,`missing:bool`;mk_abs(s,list_mk_conj(pre::ctrs)),`pre:riscvstate->bool`;mk_abs(s,post),`post:riscvstate->bool`;
     frame,`frame:riscvstate->riscvstate->bool`;reads,`rr:(int32#num)list`;writes,`wr:(int32#num)list`;
     num entry,`entry:num`;extra,`extra:bool`] in
  let stmt = list_mk_forall(`pc:num`::public@cs,bind
    `aligned 4 (word pc:int32) /\ extra /\ c0<=256 /\ c1<=256 /\ c2<=256 /\ c3<=256 ==>
     ?delta. !e. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+entry) /\ pre s /\ read events s=e)
      (\s. read PC s=(if missing then word(pc+0x7658) else word(pc+0x7830)) /\ post s /\
           read events s=APPEND delta e /\ memaccess_inbounds delta rr wr) frame`) in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_uniform_test_"^string_of_int entry) (entry,(if first then 0x7658 else 0x7830)) in
  let bit = MESON[BITVAL_CLAUSES] `(if p then word 1 else word 0):int32=word(bitval p)` in
  let decide j path =
    let n=if first then el j [3;4;6;8] else 5+j in
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN GEN_TAC THEN BETA_TAC THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--(n+(if first && path then 8 else 0))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[bit;BITVAL_CLAUSES;ARITH_RULE `255<c <=> ~(c<256)`] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let rec split j = ASM_CASES_TAC(pending(el j cs)) THENL
    [decide j true;(if j=3 then decide j false else split (j+1))] in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open refill dispatch" in
  prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY(fun c->SUBGOAL_THEN(vsubst[c,`n:num`] `val(word n:int32)=n`) ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC]) cs THEN
    ASSUME_TAC(ARITH_RULE `255<c3 <=> ~(c3<256)`) THEN split 0);;

let MLDSA_UNIFORM_4X_INITIAL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_dispatch true);;

let MLDSA_UNIFORM_4X_REFILL_DISPATCH  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_dispatch false);;
