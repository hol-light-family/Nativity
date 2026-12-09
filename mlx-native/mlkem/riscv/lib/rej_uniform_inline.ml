(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/layout.ml";;
needs "mlkem/riscv/lib/ntt_loop.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_trips_spec.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/steps.ml";;

(* Each loop consumes three bytes as two 12-bit candidates. Six copies use
   immediate loads from a moving pointer. The others use an index with
   separate base registers. The scalar refill reads byte 2 unconditionally. *)

type rv32_rej_addressing =
  | Rej_immediate of int * term * term
  | Rej_index of term * term * term;;

type rv32_rej_pair = {
  header: int; first_branch: int; last_branch: int; eager: bool;
  addressing: rv32_rej_addressing; count_reg: term; output_reg: term;
  modulus_reg: term; limit_reg: term; temps: term list
};;

let rv32_rej_at base i =
  if i=0 then base else vsubst[base,`p:int32`;mk_small_numeral i,`off:num`]
      `word_add p (word off):int32`;;

let rv32_rej_pc off =
  vsubst[mk_small_numeral off,`h:num`] `word(pc+h):int32`;;

let rv32_rej_addresses l =
  match l.addressing with
  | Rej_immediate(skip,from_reg,to_reg) ->
      (fun j -> rv32_rej_at `base:int32` (skip+j)),
      [`A0`,`base:int32`;from_reg,`idxw:int32`],[to_reg,`idxw:int32`]
  | Rej_index(lo,mid,hi) ->
      let addr j = rv32_rej_at `base:int32` j in
      let before j = vsubst[addr j,`p:int32`] `word_sub p idxw:int32` in
      addr,[`A0`,`idxw:int32`;lo,before 0;mid,before 1;hi,before 2],[];;

let rv32_rej_pair_stmt_for segment l =
  let addr,initial,final = rv32_rej_addresses l in
  let test0 = `val(lo:12 word) < 3329` and test1 = `val(hi:12 word) < 3329` in
  let m = vsubst[test0,`ok:bool`] `if ok then n+1 else n` in
  let room = vsubst[m,`m:num`] `m < 256` in
  let store1 = mk_conj(room,test1) in
  let count = vsubst[m,`m:num`;store1,`b:bool`] `if b then m+1 else m` in
  let dst i = vsubst[i,`i:num`] `word_add r (word(2*i)):int32` in
  let reg (r,v) = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v) in
  let state = fun cs -> mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let byte j = vsubst[addr j,`p:int32`;mk_small_numeral(8*j),`shft:num`]
    `read(memory :> bytes8 p) s = word_subword (word_join (hi:12 word) (lo:12 word):24 word) (shft,8)` in
  let pre = state([vsubst[segment,`seg:byte list`] `aligned_bytes_loaded s (word(pc+load1)) seg`;
                   reg(`PC`,rv32_rej_pc l.header);`read events s = e`] @
    map reg (initial @ [l.count_reg,`word n:int32`;l.output_reg,`r:int32`;
                        l.modulus_reg,`word 3328:int32`;l.limit_reg,`word 255:int32`]) @
    map byte (0--2)) in
  let elem = `:32 address_uarch_event` in
  let cons x xs = mk_cons x xs and cond c x y = mk_cond(c,x,y) in
  let load j = list_mk_icomb "EventLoad" [mk_pair(addr j,`1`)] in
  let store i = list_mk_icomb "EventStore" [mk_pair(dst i,`2`)] in
  let jump p target c = vsubst[rv32_rej_pc p,`j:int32`;rv32_rej_pc target,`t:int32`;
      rv32_rej_pc(p+4),`u:int32`;c,`c:bool`] `EventJump(j:int32,(if c then t else u),c)` in
  let branch = l.first_branch and last = l.last_branch in
  let loaded = mk_list((if l.eager then [load 2] else []) @ [load 0;load 1],elem) in
  let tested = cons (jump branch (branch+20) (mk_neg test0)) loaded in
  let stored = cond test0 (cons (store `n:num`) tested) tested in
  let space = cons (jump (branch+20) (last+20) (mk_neg room)) stored in
  let more = cons (jump last (last+20) (mk_neg test1))
                  (if l.eager then space else cons (load 2) space) in
  let es = cond room (cond test1 (cons(store m) more) more) space in
  let wrote i value = vsubst[dst i,`p:int32`;value,`v:12 word`]
    `read(memory :> bytes16 p) s = word_zx (v:12 word)` in
  let post = state([reg(`PC`,rv32_rej_pc(last+20));
    reg(l.count_reg,mk_comb(`word:num->int32`,count))] @ map reg final @
    [mk_imp(test0,wrote `n:num` `lo:12 word`);mk_imp(store1,wrote m `hi:12 word`);
     vsubst[es,`es:(32 address_uarch_event)list`] `read events s = APPEND es e`]) in
  let regs = mk_list(`PC`::l.count_reg::l.temps,type_of `PC`) in
  let body = vsubst[pre,`P:riscvstate->bool`;post,`Q:riscvstate->bool`;regs,`regs:((riscvstate,int32)component)list`;
                    addr 0,`src:int32`]
    `n<256 /\ aligned 2 r /\
     ALL (nonoverlapping (r,512)) [src,3;word(pc+load1),load1_size] ==>
     ensures riscv P Q (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add r (word(2*n)),2*(256-n))])` in
  list_mk_forall([`e:(32 address_uarch_event)list`;`r:int32`;`n:num`;`base:int32`;
                  `idxw:int32`;`lo:12 word`;`hi:12 word`;`pc:num`],body);;

let RV32_REJ_FIELD_VAL = prove
 (`!x:12 word. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_32;DIMINDEX_CONV `dimindex(:12)`;ARITH]);;

let RV32_REJ_THIRD_BYTE = prove
 (`!r src:int32. !n. n < 256 /\ nonoverlapping (r,512) (src,3) ==>
   nonoverlapping (word_add r (word(2*n)),2) (word_add src (word 2),1)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let RV32_REJ_NORM =
  [GSYM WORD_ADD; WORD_SHL_WORD; ARITH_RULE `2 EXP 1 = 2`;
   ARITH_RULE `3328 < v <=> ~(v < 3329)`;
   ARITH_RULE `255 < v <=> ~(v < 256)`; RV32_REJ_FIELD_VAL;
   BITBLAST_RULE `word_zx(word_zx (x:12 word):int32):int16 = word_zx x`];;

let RV32_REJ_FIELD_TAC x =
  FIRST_X_ASSUM(fun th ->
    let l,v = dest_eq(concl th) in
    if not (can (term_match [] `read (c:(riscvstate,int32)component) s`) l &&
            can (term_match [] `word_or (a:int32) b`) v)
    then failwith "RV32_REJ_FIELD_TAC" else
    ASSUME_TAC(TRANS th (BITBLAST_RULE(mk_eq(v,mk_comb(`word_zx:12 word->int32`,x))))));;

let RV32_REJ_PATH_TAC l exec low room high =
  let m = if low then `n+1` else `n:num` in
  let small k = vsubst[k,`k:num`] `val(word k:int32) = k` in
  let state = RULE_ASSUM_TAC in
  let rewrite = ASSUM_LIST(fun ths ->
    let facts = filter (fun th -> not (exists (fun v -> type_of v = `:riscvstate`)
                                               (frees(concl th)))) ths in
    state(fun th -> if exists (fun v -> type_of v = `:riscvstate`) (frees(concl th))
                    then REWRITE_RULE (facts @ RV32_REJ_NORM) th else th)) in
  let step n = RV32_IMAGE_STEPS_TAC exec [n] in
  let run from count = MAP_EVERY (fun k -> step k THEN
    (match l.addressing with Rej_index _ -> state(REWRITE_RULE
       [WORD_RULE `word_add (word_sub p idxw) idxw:int32 = p`])
     | _ -> ALL_TAC)) (from--(from+count-1)) in
  let first = (l.first_branch-l.header)/4 in
  let common = first+2+(if low then 4 else 0) in
  let third = (l.last_branch-(l.first_branch+24))/4 in
  let last = common+third+1 in
  let addr,_,_ = rv32_rej_addresses l in
  (if low && room && not l.eager then
     let a = addr 2 in
     let p = vsubst[addr 0,`p:int32`] `word_add p (word 2):int32` in
     SUBGOAL_THEN (vsubst[a,`q:int32`]
       `nonoverlapping (word_add r (word(2*n)),2) (q:int32,1)`) ASSUME_TAC THENL
      [SUBST1_TAC(WORD_RULE(mk_eq(a,p))) THEN MATCH_MP_TAC RV32_REJ_THIRD_BYTE THEN
       ASM_REWRITE_TAC[]; ALL_TAC]
   else ALL_TAC) THEN
  MAP_EVERY (fun k -> SUBGOAL_THEN (vsubst[k,`k:num`]
    `aligned 2 (word_add r (word(2*k)):int32)`) ASSUME_TAC THENL
       [RV32_NTT_ALIGNED_TAC;ALL_TAC]) [`n:num`;`n+1`] THEN
  SUBGOAL_THEN (mk_conj(small `n:num`,small `n+1`)) STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (if room then mk_binop `(<):num->num->bool` m `256`
               else mk_neg(mk_binop `(<):num->num->bool` m `256`)) ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN run 1 first THEN RV32_REJ_FIELD_TAC `lo:12 word` THEN
  step (first+1) THEN rewrite THEN
  (if low then run (first+2) 3 THEN rewrite THEN step(first+5) else ALL_TAC) THEN
  step common THEN rewrite THEN
  (if room then run (common+1) third THEN RV32_REJ_FIELD_TAC `hi:12 word` THEN
    step last THEN rewrite THEN
    (if high then run (last+1) 3 THEN rewrite THEN step(last+4) else ALL_TAC)
   else ALL_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(APPEND::RV32_REJ_NORM) THEN
  PURE_REWRITE_TAC[GSYM NOT_LT] THEN ASM_REWRITE_TAC[];;

let RV32_REJ_PAIR_RULE_FOR segment l exec =
  let run a b c = RV32_REJ_PATH_TAC l exec a b c in
  let second a = ASM_CASES_TAC `val(hi:12 word)<3329` THENL
    [run a true true;run a true false] in
  prove(rv32_rej_pair_stmt_for segment l,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ASM_CASES_TAC `val(lo:12 word)<3329` THENL
     [ASM_CASES_TAC `n+1<256` THENL [second true;run true false false];
      second false]);;

(* The first squeeze supplies 168 three-byte groups, and refills supply 56.
   The index in the immediate-load loops points one group ahead. Both exits
   of the indexed refill loops reach the same PC by different branches. *)

let rv32_rej_control l =
  let refill = mem l.header [0xb58c;0xb1e8;0xb27c;0xb2f0;0xb368;0xbe34;0xbec8;0xbf3c;0xbfb4] in
  let groups = if refill then 56 else 168 in
  let tail = l.last_branch+20 in
  let back = match l.addressing with Rej_index _ -> tail+8 | Rej_immediate _ -> tail+12 in
  let exit,extra = if l.header=0xb58c then 0xb570,true else
                   if l.header=0xb1e8 then 0xb26c,true else
                   if l.header=0xbe34 then 0xbeb8,true else back+4,false in
  let limit = if not refill then `A3` else if l.header=0xb58c then `S8` else `S7` in
  groups,limit,tail,back,exit,extra;;

let rv32_rej_tail_parts_for segment l =
  let groups,limit,tail,back,exit,extra = rv32_rej_control l in
  let g = mk_small_numeral groups in
  let keep = vsubst[g,`g:num`] `i+1<g` in
  let ptr j = vsubst[j,`j:num`] `word_add buf (word(3*j)):int32` in
  let idx j = vsubst[j,`j:num`] `word(3*j):int32` in
  let input,output,regs = match l.addressing with
   | Rej_index _ -> [`A0`,idx `i:num`],[`A0`,idx `i+1`],[`A0`]
   | Rej_immediate(_,from_reg,to_reg) ->
      [`A0`,ptr `i:num`;to_reg,idx `i+1`],
      [`A0`,ptr `i+1`;from_reg,idx `(i+1)+1`],[`A0`;from_reg] in
  let regs_of cs = map (fun (r,v) -> mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v)) cs in
  let loc x = mk_eq(`read PC s`,rv32_rej_pc x) in
  let pre = list_mk_conj([vsubst[segment,`seg:byte list`] `aligned_bytes_loaded s (word(pc+load1)) seg`;
                          loc tail;`read events s = e`] @ regs_of(input @
    [l.count_reg,`word total:int32`;l.limit_reg,`word 255:int32`;
     limit,mk_comb(`word:num->int32`,mk_small_numeral(3*groups-2))])) in
  let src p = rv32_rej_pc p in
  let jump p q c = vsubst[src p,`p:int32`;src q,`q:int32`;src(p+4),`u:int32`;c,`c:bool`]
     `EventJump(p:int32,(if c then q else u),c)` in
  let unit_ev j = mk_list([j],`:32 address_uarch_event`) in
  let first = unit_ev(jump tail exit `total=256`) in
  let evs = mk_cons (jump back l.header keep) first in
  let evs = if extra then mk_cond(keep,evs,mk_cons(jump (back+4) exit `T`) evs) else evs in
  let es = mk_cond(`total=256`,first,evs) in
  let again = mk_conj(`total<256`,keep) in
  let pc = vsubst[again,`again:bool`;mk_small_numeral l.header,`header:num`;
                   mk_small_numeral exit,`stop:num`]
                 `read PC s = word(if again then pc+header else pc+stop)` in
  let post = list_mk_conj[pc;mk_imp(again,list_mk_conj(regs_of output));
    vsubst[es,`es:(32 address_uarch_event)list`] `read events s = APPEND es e`] in
  let body = vsubst[g,`g:num`;mk_abs(`s:riscvstate`,pre),`P:riscvstate->bool`;
    mk_abs(`s:riscvstate`,post),`Q:riscvstate->bool`;
    mk_list(`PC`::regs,type_of `PC`),`rs:((riscvstate,int32)component)list`]
    `i < g /\ total <= 256 ==> ensures riscv P Q
       (MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE [events])` in
  let args = [`e:(32 address_uarch_event)list`;`total:num`;`i:num`;`pc:num`] @
             (match l.addressing with Rej_index _ -> [] | _ -> [`buf:int32`]) in
  list_mk_forall(args,body),again,es;;

let RV32_REJ_TAIL_RULE_FOR segment l exec =
  let stmt,_,_ = rv32_rej_tail_parts_for segment l in
  let groups,_,_,back,_,extra = rv32_rej_control l in
  let count = match l.addressing with Rej_index _ -> 2 | Rej_immediate _ -> 3 in
  let num j = mk_small_numeral j in
  let bound = vsubst[num groups,`g:num`] `i+1<g` in
  let simp = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
    ARITH_RULE `3*i+3=3*(i+1)`; ARITH_RULE `(3*i+3)+3=3*((i+1)+1)`] in
  let cond p b = if b then p else mk_neg p in
  let path full more =
    let taken = cond `255 < total` full in
    let next = cond (vsubst[num(3*groups-2),`u:num`] `3*(i+1)<u`) more in
    SUBGOAL_THEN taken ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    (if full then ALL_TAC else SUBGOAL_THEN next ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
    SUBGOAL_THEN `val(word total:int32) = total /\ val(word(3*(i+1)):int32) = 3*(i+1)`
      STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
                              CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
    (if full then ALL_TAC else RV32_IMAGE_STEPS_TAC exec (2--count) THEN
      RULE_ASSUM_TAC(REWRITE_RULE simp) THEN RV32_IMAGE_STEPS_TAC exec [count+1] THEN
      (if extra && not more then RV32_IMAGE_STEPS_TAC exec [count+2] else ALL_TAC)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(APPEND::simp) THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `total=256` THENL
    [path true false;ASM_CASES_TAC bound THENL [path false true;path false false]]);;

let RV32_REJ_COUNT_BOUND = prove
 (`!n lo hi. n<256 ==> n+LENGTH(rv32_rej_piece n lo hi)<=256`,
  REWRITE_TAC[rv32_rej_piece;LENGTH_SUB_LIST] THEN ARITH_TAC);;

let RV32_REJ_NORM_CONV =
  let combine = REWRITE_CONV
    [WORD_RULE `word_sub (word_add (word_add p x) y) x:int32 = word_add p y`;
     WORD_RULE `word_sub (word_add p x) x:int32 = p`;
     GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] in
  let number t =
    let h,args = strip_comb t in
    if h = `word:num->int32` && length args=1 then RAND_CONV NUM_NORMALIZE_CONV t
    else failwith "RV32_REJ_NORM_CONV" in
  combine THENC ONCE_DEPTH_CONV number;;

let rv32_rej_components th =
  let ant,ens = dest_imp(concl th) in
  let _,args = strip_comb ens in ant,el 1 args,el 2 args,el 3 args;;

let rv32_rej_regular_step_for sim l pair tail =
  let groups,limit,_,_,_,_ = rv32_rej_control l in
  let lo = `lo:12 word` and hi = `hi:12 word` in
  let count = `n+LENGTH(rv32_rej_piece n lo hi)` in
  let idxw = match l.addressing with Rej_index _ -> `word(3*i):int32`
                                     | _ -> `word(3*(i+1)):int32` in
  let buf = `word_add buf (word(3*i)):int32` in
  let p = SPECL [`e:(32 address_uarch_event)list`;`r:int32`;`n:num`;buf;idxw;lo;hi;`pc:num`] pair in
  let q = SPECL ([`e:(32 address_uarch_event)list`;count;`i:num`;`pc:num`] @
                 (match l.addressing with Rej_index _ -> [] | _ -> [`buf:int32`])) tail in
  let p = CONV_RULE RV32_REJ_NORM_CONV p and q = CONV_RULE RV32_REJ_NORM_CONV q in
  let hyps,pre,post,pframe = rv32_rej_components p and _,_,out,qframe = rv32_rej_components q in
  let vals pr = conjuncts(snd(dest_abs pr)) in
  let reg r v = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v) in
  let state cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let p_regs = dest_list(rand(lhand pframe)) and q_regs = dest_list(rand(lhand qframe)) in
  let regs = mk_list(union p_regs q_regs,type_of `PC`) in
  let frame = subst[list_mk_icomb "MAYCHANGE" [regs],lhand pframe] pframe in
  let reads = vals pre @ [reg limit (mk_comb(`word:num->int32`,mk_small_numeral(3*groups-2)))] in
  let es tm = lhand(rhs(last(vals tm))) in
  let events = list_mk_icomb "APPEND" [es out;es post] in
  let args = [`r:int32`;`n:num`;`buf:int32`;`i:num`;lo;hi;`pc:num`] in
  let typ = itlist (fun t a -> mk_fun_ty (type_of t) a) args (type_of events) in
  let name = Printf.sprintf "rv32_rej_events_%x" l.header in
  let fn = try mk_const(name,[]) with Failure _ -> mk_var(name,typ) in
  let def = new_definition(mk_eq(list_mk_comb(fn,args),events)) in
  let evs = lhs(concl(SPEC_ALL def)) in
  let output = butlast(vals out) @
    [reg l.count_reg (mk_comb(`word:num->int32`,count));
     `read(memory :> bytes(word_add r (word(2*n)),2*LENGTH(rv32_rej_piece n lo hi))) s =
       num_of_wordlist(rv32_rej_piece n lo hi)`;
     vsubst[evs,`es:(32 address_uarch_event)list`] `read events s = APPEND es e`] in
  let req = list_mk_conj(vsubst[mk_small_numeral groups,`g:num`] `i<g` :: conjuncts hyps) in
  let stmt = list_mk_forall(`e:(32 address_uarch_event)list`::args,
    mk_imp(req,list_mk_icomb "ensures" [`riscv`;state reads;state output;frame])) in
  let valth = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL RV32_REJ_PIECE_LEN) in
  let result = prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(MATCH_MP valth (ASSUME `n<256`)) THEN DISCH_THEN(fun ct ->
    ENSURES_INIT_TAC "s0" THEN MP_TAC(INST [`read events s0`,`e:(32 address_uarch_event)list`] p) THEN
    ASM_REWRITE_TAC[GSYM ct;ALL;NONOVERLAPPING_CLAUSES] THEN RISCV_BIGSTEP_TAC sim "s1" THEN
    SUBGOAL_THEN `read(memory :> bytes(word_add r (word(2*n)),2*LENGTH(rv32_rej_piece n lo hi))) s1 =
                 num_of_wordlist(rv32_rej_piece n lo hi)` ASSUME_TAC THENL
     [MATCH_MP_TAC RV32_REJ_PIECE_BYTES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if lhs(concl th) <> `read events s1` then failwith "events" else
      MP_TAC(INST [rhs(concl th),`e:(32 address_uarch_event)list`] q)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RV32_REJ_COUNT_BOUND];ALL_TAC] THEN RISCV_BIGSTEP_TAC sim "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[def;GSYM APPEND_ASSOC;NOT_LT])) in
  result,def;;

let rv32_rej_input l =
  match l.addressing with Rej_index _ -> `buf:int32`
  | Rej_immediate(off,_,_) -> rv32_rej_at `buf:int32` off;;

let RV32_REJ_EVENTS_INBOUNDS l def =
  let groups,_,_,_,_,_ = rv32_rej_control l in
  let evs = lhs(concl(SPEC_ALL def)) in
  let tm = vsubst[evs,`es:(32 address_uarch_event)list`;mk_small_numeral groups,`g:num`;
                   mk_small_numeral(3*groups),`len:num`;rv32_rej_input l,`src:int32`]
     `i<g /\ n<256 ==> memaccess_inbounds es [src:int32,len] [r:int32,512]` in
  prove(list_mk_forall(frees tm,tm),
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[def;MEMACCESS_INBOUNDS_APPEND] THEN
    ASM_CASES_TAC `val(lo:12 word) < 3329` THEN ASM_CASES_TAC `n+1<256` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let rv32_rej_loop_rule_for segment sim l (step,events) bounds =
  let groups,_,_,_,exit,_ = rv32_rej_control l in
  let g = mk_small_numeral groups and bytes = mk_small_numeral(3*groups) in
  let src = rv32_rej_input l in
  let at tm = vsubst[g,`g:num`;bytes,`size:num`;src,`src:int32`] tm in
  let trips = at `rv32_rej_trips off g xs` in
  let raw = `rv32_rej_prefix xs i` and written = `rv32_rej_written off xs i` in
  let n = `off+LENGTH(rv32_rej_prefix xs i)` in
  let lo = `EL (2*i) xs:12 word` and hi = `EL (2*i+1) xs:12 word` in
  let es = mk_abs(`i:num`,list_mk_comb(fst(strip_comb(lhs(concl(SPEC_ALL events)))),
    [`r:int32`;n;`buf:int32`;`i:num`;lo;hi;`pc:num`])) in
  let norm th = CONV_RULE RV32_REJ_NORM_CONV th in
  let _,pre,_,frame = rv32_rej_components(SPEC_ALL step) in
  let is_reg tm =
    try let a = rand(rator(lhs tm)) in
        is_const a && not(mem a [`PC`;`events`;l.count_reg]) with Failure _ -> false in
  let regs = list_mk_conj(filter is_reg (conjuncts(snd(dest_abs pre)))) in
  let pc a = mk_eq(`read PC s`,rv32_rej_pc a) in
  let state cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let code = vsubst[segment,`seg:byte list`] `aligned_bytes_loaded s (word(pc+load1)) seg` in
  let input = at `read(memory :> bytes(src:int32,size)) s = num_of_wordlist (xs:(12 word)list)` in
  let counter v = mk_eq(list_mk_icomb "read" [l.count_reg;`s:riscvstate`],
                        mk_comb(`word:num->int32`,v)) in
  let data seq = vsubst[seq,`ys:int16 list`]
    `read(memory :> bytes(word_add r (word(2*off)),2*LENGTH(ys:int16 list))) s = num_of_wordlist ys` in
  let trace i = vsubst[es,`evfn:num->(32 address_uarch_event)list`;i,`j:num`]
    `read events s = APPEND (ENUMERATEL j evfn) e` in
  let inv = mk_abs(`i:num`,state[input;mk_imp(mk_binop `(<):num->num->bool` `i:num` trips,regs);
    counter `off+LENGTH(rv32_rej_written off xs i)`;data written;trace `i:num`]) in
  let pre = state ([code;pc l.header;input;counter `off:num`;`read events s = e`] @
                   [vsubst[`0`,`i:num`] regs]) in
  let ys = `SUB_LIST(0,256-off)(rv32_rej_sample xs)` in
  let answer = state[pc exit;counter(vsubst[ys,`ys:int16 list`] `off+LENGTH(ys:int16 list)`);data ys;trace trips;
    vsubst[es,`evfn:num->(32 address_uarch_event)list`;trips,`t:num`;bytes,`size:num`;src,`src:int32`]
         `memaccess_inbounds (ENUMERATEL t evfn) [src:int32,size] [r:int32,512]`] in
  let frame = vsubst[`off:num`,`n:num`] frame in
  let req = at `off<256 /\ LENGTH(xs:(12 word)list)=2*g /\ aligned 2 r /\
                  ALL (nonoverlapping (r,512)) [src:int32,size;word(pc+load1),load1_size]` in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`r:int32`;`off:num`;`buf:int32`;
                             `xs:(12 word)list`;`pc:num`],
    mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;answer;frame])) in
  let trips_th th = SPECL[`off:num`;g;`xs:(12 word)list`] th in
  let geti th = SPECL[`off:num`;g;`xs:(12 word)list`;`i:num`] th in
  let load = SPECL[src;bytes;`xs:(12 word)list`;`i:num`;`s0:riscvstate`] RV32_REJ_GROUP_BYTES in
  let body = SPECL[`read events s0`;`r:int32`;n;`buf:int32`;`i:num`;lo;hi;`pc:num`] step in
  let pieces = `rv32_rej_piece (off+LENGTH(rv32_rej_prefix xs i)) (EL (2*i) xs) (EL (2*i+1) xs)` in
  let induct_tac =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
      (ASSUME(mk_binop `(<):num->num->bool` `i:num` trips)))) THEN
    MP_TAC(geti RV32_REJ_WRITTEN_BEFORE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];DISCH_TAC] THEN
    MP_TAC(geti RV32_REJ_MORE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];DISCH_TAC] THEN
    MP_TAC(SPECL[`xs:(12 word)list`;`off:num`;`i:num`] RV32_REJ_PREFIX_CAPPED_STEP) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM rv32_rej_written] THEN DISCH_TAC THEN
    ABBREV_TAC `L=rv32_rej_prefix xs i` THEN ABBREV_TAC (mk_eq(`J:int16 list`,subst[`L:int16 list`,raw] pieces)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;ADD_ASSOC]) THEN
    SUBGOAL_THEN (at `i+1<rv32_rej_trips off g xs <=>
                    (off+LENGTH(L:int16 list))+LENGTH(J:int16 list)<256 /\ i+1<g`) (LABEL_TAC "next") THENL
     [ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_MESON_TAC[LENGTH_APPEND;ADD_ASSOC];ALL_TAC] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;ADD_ASSOC] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC load THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    DISCH_THEN(MAP_EVERY (ASSUME_TAC o norm) o CONJUNCTS) THEN
    MP_TAC body THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    CONV_TAC RV32_REJ_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC sim "s1" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;ADD_ASSOC;ENUMERATEL_ADD1;GSYM APPEND_ASSOC] THEN
    USE_THEN "next" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REPEAT CONJ_TAC THEN FIRST
     [DISCH_TAC THEN CONV_TAC RV32_REJ_NORM_CONV THEN ASM_SIMP_TAC[] THEN NO_TAC;
      MP_TAC(norm(SPECL[`word_add r (word(2*off)):int32`;`L:int16 list`;`J:int16 list`;`s1:riscvstate`]
                        RV32_READ_BYTES16_APPEND)) THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN NO_TAC;
      AP_TERM_TAC THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(trips_th RV32_REJ_TRIPS) THEN ASM_REWRITE_TAC[ARITH;LET_DEF;LET_END_DEF] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    ENSURES_WHILE_UP2_TAC trips (rand(rv32_rej_pc l.header)) (rand(rv32_rej_pc exit)) inv THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rv32_rej_written;RV32_REJ_PREFIX_0;SUB_LIST_CLAUSES;
           LENGTH;ADD_CLAUSES;ENUMERATEL;APPEND;MULT_CLAUSES;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;num_of_wordlist];
        SUBSUMED_ID_MAYCHANGE_TAC];
      induct_tac;
      MP_TAC(trips_th RV32_REJ_FINISHED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC bounds THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
