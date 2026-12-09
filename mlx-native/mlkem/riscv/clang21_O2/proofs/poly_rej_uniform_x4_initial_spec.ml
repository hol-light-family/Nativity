(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_loop_spec.ml";;

let rv32_rej_lane j f = mk_comb(f,mk_small_numeral j);;
let rv32_rej_out j = mk_var("out"^string_of_int j,`:int32`);;
let rv32_rej_fields j = rv32_rej_lane j `fields:num->(12 word)list`;;
let rv32_rej_slots sp = map (fun j -> rv32_rej_at sp (832+512*j)) (0--3);;
let rv32_rej_output_regs = [`S4`;`S3`;`S2`;`S1`];;
let rv32_rej_count_regs = [`S10`;`S11`;`S5`;`S6`];;
let rv32_rej_flag_regs = [`T1`;`T3`;`T2`;`A1`];;
let rv32_rej_reg r v = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v);;

let RV32_REJ_LEN_WORD_STMT =
 `!xs:(12 word)list. val(word(LENGTH(SUB_LIST(0,256)(rv32_rej_sample xs))):int32) =
                       LENGTH(SUB_LIST(0,256)(rv32_rej_sample xs))`;;

let RV32_REJ_LEN_WORD = assume_spec RV32_REJ_LEN_WORD_STMT;;

let RV32_REJ_X4_INITIAL_PROOF () =
  let all f = map f (0--3) in
  let slots = rv32_rej_slots `sp:int32` and base = rv32_rej_at `sp:int32` 832 in
  let nums j = vsubst[rv32_rej_fields j,`xs:(12 word)list`] `SUB_LIST(0,256)(rv32_rej_sample xs)` in
  let len j = mk_comb(`LENGTH:int16 list->num`,nums j) in
  let inputs = mk_list(all (fun j -> mk_pair(el j slots,`504`)),`:int32#num`) in
  let outputs = mk_list(all (fun j -> mk_pair(rv32_rej_out j,`512`)),`:int32#num`) in
  let stmt t = vsubst[inputs,`inputs:(int32#num)list`;outputs,`outputs:(int32#num)list`] t in
  let req = stmt `PAIRWISE nonoverlapping (outputs:(int32#num)list) /\
        ALLPAIRS nonoverlapping outputs (CONS (word(pc+load1):int32,load1_size) inputs)` in
  let req = list_mk_conj(req::all(fun j -> mk_conj(mk_comb(`aligned 2:int32->bool`,rv32_rej_out j),
                                            mk_eq(mk_comb(`LENGTH:(12 word)list->num`,rv32_rej_fields j),`336`)))) in
  let pre = mk_abs(`s:riscvstate`,list_mk_conj
    ([`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;
      rv32_rej_reg `PC` (rv32_rej_pc 0xaf2c);`read SP s=sp`;rv32_rej_reg `S5` base;`read events s=e`] @
     all(fun j -> rv32_rej_reg (el j rv32_rej_output_regs) (rv32_rej_out j)) @
     all(fun j -> vsubst[el j slots,`p:int32`;rv32_rej_fields j,`xs:(12 word)list`]
       `read(memory :> bytes(p,504)) s = num_of_wordlist (xs:(12 word)list)`))) in
  let allregs = mk_list([`PC`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`;`T0`;`T1`;`T2`;`T3`]@
                        rv32_rej_count_regs,type_of `PC`) in
  let writes = mk_list(all(fun j->vsubst[rv32_rej_out j,`r:int32`] `memory :> bytes(r:int32,512)`),
                       type_of `memory :> bytes(r:int32,512)`) in
  let frame = vsubst[allregs,`rs:((riscvstate,int32)component)list`;writes,`ws:((riscvstate,num)component)list`]
    `MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
     MAYCHANGE (ws:((riscvstate,num)component)list)` in
  let loops = all(fun j ->
    let th = el (j+2) RV32_REJ_LOOPS in
    SPECL[`e:(32 address_uarch_event)list`;rv32_rej_out j;`0`;base;rv32_rej_fields j;`pc:num`] th
    |> REWRITE_RULE[MULT_CLAUSES;ADD_CLAUSES;SUB_0;WORD_ADD_0;ARITH] |> CONV_RULE RV32_REJ_NORM_CONV) in
  let traces = map (fun th -> let _,_,post,_ = rv32_rej_components th in
    lhand(rhs(el 3 (conjuncts(snd(dest_abs post)))))) loops in
  let evs = end_itlist (fun a b -> list_mk_icomb "APPEND" [a;b]) (rev traces) in
  let fn = `rv32_rej_x4_initial_events:int32->int32->int32->int32->int32->(num->(12 word)list)->num->(32 address_uarch_event)list` in
  let args = all rv32_rej_out @ [`sp:int32`;`fields:num->(12 word)list`;`pc:num`] in
  let events = new_definition(mk_eq(list_mk_comb(fn,args),evs)) in
  let post = mk_abs(`s:riscvstate`,list_mk_conj
    ([rv32_rej_reg `PC` (rv32_rej_pc 0xb140);rv32_rej_reg `T0` (rv32_rej_at `sp:int32` 833)] @
     all(fun j -> rv32_rej_reg (el j rv32_rej_count_regs) (mk_comb(`word:num->int32`,len j))) @
     map (fun j -> rv32_rej_reg (el j rv32_rej_flag_regs) (vsubst[len j,`c:num`] `if c<256 then word 1:int32 else word 0`)) (0--2) @
     all(fun j -> vsubst[rv32_rej_out j,`r:int32`;nums j,`ys:int16 list`]
       `read(memory :> bytes(r,2*LENGTH(ys:int16 list))) s = num_of_wordlist ys`) @
     [stmt(vsubst[lhs(concl(SPEC_ALL events)),`es:(32 address_uarch_event)list`]
       `read events s = APPEND es e /\ memaccess_inbounds es inputs outputs`)])) in
  let full = list_mk_forall(`e:(32 address_uarch_event)list`::args,
             mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame])) in
  let exec = RV32_REJ_X4_EXEC in
  let call j =
    let s = mk_var("s"^string_of_int(8+9*j),`:riscvstate`) in
    FIRST_ASSUM(fun th -> if lhs(concl th) <> mk_comb(`read events`,s) then failwith "events" else
       MP_TAC(INST[rhs(concl th),`e:(32 address_uarch_event)list`] (el j loops))) THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int(9+9*j)) in
  let result = prove(full,REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN MAP_EVERY (fun j -> SUBGOAL_THEN (mk_binop `(<=):num->num->bool` (len j) `256`)
      ASSUME_TAC THENL [REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC;ALL_TAC]) (0--3) THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun j -> RV32_IMAGE_STEPS_TAC exec ((1+9*j)--(8+9*j)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RV32_REJ_LEN_WORD]) THEN
      call j) (0--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[events;GSYM APPEND_ASSOC;RV32_REJ_LEN_WORD] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC) in
  result;;

let RV32_REJ_X4_INITIAL = assuming_proofs RV32_REJ_X4_INITIAL_PROOF;;
