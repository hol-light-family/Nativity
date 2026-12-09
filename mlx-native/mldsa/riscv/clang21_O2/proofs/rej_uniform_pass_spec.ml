(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_buffer_spec.ml";;

let mldsa_rv32_uniform_pass_iter = new_definition
 `mldsa_rv32_uniform_pass_iter head body length_branch counter_branch exit groups pc (a:int32) (src:int32) off b i =
    let ip = \n. word(pc+n):int32 in let p = word_add src (word(3*i)) in
    let k = off+LENGTH(mld_rej_uniform_list b i) in let k' = off+LENGTH(mld_rej_uniform_list b (i+1)) in
    let read3 = [EventLoad(word_add p (word 2),1);EventLoad(p,1);EventLoad(word_add p (word 1),1)] in
    let accepted = if val(mld_rej_uniform_cand b i)<8380417
      then [EventStore(word_add a (word(4*k)),4);EventJump(ip(body+32),ip(body+36),F)]
      else [EventJump(ip(body+32),ip(body+52),T)] in
    let backedge = if i+1<groups then
      APPEND (if k'<256 \/ counter_branch+4=exit then [] else [EventJump(ip(counter_branch+4),ip exit,T)])
        [EventJump(ip counter_branch,(if k'<256 then ip head else ip(counter_branch+4)),(k'<256));
         EventJump(ip length_branch,ip(length_branch+4),F)]
      else [EventJump(ip length_branch,ip exit,T)] in
    APPEND backedge (APPEND accepted read3)`;;

(* The initial buffers hold 280 candidates, the refills 56. One group
   reconstructs three pointers from a byte index. The other groups move
   their input pointers only on the path past the buffer-length test.
   At that test the current byte index is already three ahead. *)
let mldsa_rv32_uniform_pass ?image indexed head exit bytes bases pos limit lenreg cap ctr out temps cand =
  let num = mk_small_numeral in
  let body = head+(if indexed then 12 else 0) in
  let guard = body+(if indexed then 56 else 52) in
  let branch = guard+(if indexed then 4 else 8+4*length bases) in
  let groups = bytes/3 in
  let reg = list_mk_icomb "read" in
  let src = `src:int32` and a = `a:int32` and i = `i:num` and s = `s:riscvstate` in
  let address p n = if n=0 then p else list_mk_icomb (if n>0 then "word_add" else "word_sub") [p;mk_icomb(`word:num->int32`,num(abs n))] in
  let ptr t = vsubst[t,i] `word_add src (word(3*i)):int32` in
  let ix = if indexed then `3*i:num` else `3*(i+1):num` in
  let pointers t = list_mk_conj(mk_eq(reg[pos;s],mk_icomb(`word:num->int32`,vsubst[t,i] ix)) ::
      map(fun (r,k)->mk_eq(reg[r;s],address (if indexed then src else ptr t) k)) bases) in
  let hold = list_mk_conj[mk_eq(reg[out;s],a);mk_eq(reg[limit;s],`word 8380416:int32`);
      mk_eq(reg[lenreg;s],mk_icomb(`word:num->int32`,num(bytes-3)));mk_eq(reg[cap;s],`word 256:int32`)] in
  let rs = setify(`PC`::ctr::pos::temps @ (if indexed then [] else map fst bases)) in
  let segment_va, image_end, code, exec, sp_arg =
    match image with
    | None ->
        let exec = MLDSA_SIGNING_EXEC ("mldsa_uniform_groups_" ^ string_of_int head)
          (head,branch+(if branch+4=exit then 4 else 8)) in
        0x4440,0x16f4c,`rv32im_mldsa_multilevel_O2_load1`,exec,[]
    | Some (segment_va,image_end,code,exec) ->
        segment_va,image_end,code,exec,[`read SP s`] in
  let bind = vsubst[num segment_va,`segment_va:num`;num image_end,`image_end:num`;code,`code:byte list`;num head,`head:num`;num exit,`exit:num`;num bytes,`buflen:num`;
     mk_abs(s,hold),`fixed:riscvstate->bool`;mk_abs(s,pointers `0`),`start:riscvstate->bool`;
     mk_abs(s,pointers i),`running:riscvstate->bool`;ctr,`ctr:(riscvstate,int32)component`;
     mk_list(rs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let iter = list_mk_icomb "mldsa_rv32_uniform_pass_iter" [num head;num body;num guard;num branch;num exit;num groups;
    `pc:num`;a;src;`off:num`;`b:num->byte`] in
  let hist t = list_mk_icomb "ENUMERATEL" [t;iter] in
  let start = `word_add a (word(4*off)):int32` in
  let l = `LENGTH(mld_rej_uniform_list b i)` and nextl = `LENGTH(mld_rej_uniform_list b (i+1))` in
  let k = `off+LENGTH(mld_rej_uniform_list b i)` in
  let kp = `off+LENGTH(mld_rej_uniform_list b (i+1))` in
  let dst = vsubst[k,`k:num`] `word_add a (word(4*k)):int32` in
  let rw t = rhs(concl((DEPTH_CONV BETA_CONV THENC REWRITE_CONV[ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0])t)) in
  let inv = list_mk_abs([i;s],rw(bind(vsubst[hist i,`h:(32 address_uarch_event)list`;start,`suffix:int32`]
    `(i<g ==> running s) /\ fixed s /\ read ctr s = (word(off+LENGTH(mld_rej_uniform_list b i)):int32) /\
      read(memory :> bytes(src,buflen)) s = B /\
      read(memory :> bytes(suffix,4*LENGTH(mld_rej_uniform_list b i))) s = num_of_wordlist(mld_rej_uniform_list b i) /\
      read events s = APPEND h e /\ memaccess_inbounds h [src,buflen] [suffix,4*(256-off)]`))) in
  let post = rw(bind(vsubst[hist `g:num`,`h:(32 address_uarch_event)list`;start,`suffix:int32`]
    `read PC s = word(pc+exit) /\ read ctr s = (word(mld_rej_uniform_ctr 256 off b buflen):int32) /\
      read(memory :> bytes(suffix,4*LENGTH(mld_rej_uniform_list b g))) s = num_of_wordlist(mld_rej_uniform_list b g) /\
      read events s = APPEND h e /\ memaccess_inbounds h [src,buflen] [suffix,4*(256-off)]`)) in
  let pre = rw(bind `aligned_bytes_loaded s (word(pc+segment_va)) code /\
      read PC s = word(pc+head) /\ read ctr s = (word off:int32) /\ start s /\ fixed s /\
      read(memory :> bytes(src,buflen)) s = B /\ read events s = e`) in
  let frame = bind(vsubst[start,`suffix:int32`] `MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(suffix,4*(256-off))]`) in
  let run = list_mk_icomb "ensures" [`riscv`;mk_abs(s,pre);mk_abs(s,post);frame] in
  let core = vsubst[bind `mld_rej_uniform_groups 256 off b buflen`,`g:num`] run in
  let core = vsubst[`mldsa_rv32_buffer_byte B`,`b:num->byte`] core in
  let ant = bind `aligned 4 (word pc:int32) /\ aligned 4 (a:int32) /\ off<256 /\ nonoverlapping (a,1024) (word pc,image_end) /\
                  nonoverlapping (a,1024) (src,buflen)` in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`pc:num`;a;src;`off:num`;`B:num`],mk_imp(ant,core)) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open uniform pass" in
  let extbase = WORD_RULE `word_add (word_add a (word(4*off))) (word(4*l)):int32 = word_add a (word(4*(off+l)))` in
  let ptrstep n =
    let lhs = address (ptr i) n and rhs = address (ptr `i+1`) n in
    WORD_RULE(mk_eq(list_mk_icomb "word_add" [lhs;`word 3:int32`],rhs)) in
  let ptrnext = map(fun (_,n)->ptrstep n) bases in
  let incr t = prove(vsubst[t,`t:num`] `word_add (word(3*t)) (word 3):int32 = word(3*(t+1))`,
      REWRITE_TAC[GSYM WORD_ADD;ARITH_RULE `3*(n+1)=3*n+3`]) in
  let value_reg state = mk_eq(reg[ctr;state],mk_icomb(`word:num->int32`,kp)) in
  let norm = CONV_RULE(DEPTH_CONV NUM_RED_CONV) in
  let b = `b:num->byte` and g= `g:num` in
  let count = [`256`;`off:num`;b;num bytes] in
  let eqbuf tm = vsubst[num groups,`groups:num`;num bytes,`buflen:num`;num(bytes-3),`last:num`] tm in
  let n = if indexed then 4 else 1 in
  let sname n = mk_var("s" ^ string_of_int n,`:riscvstate`) in
  let candidate_tac =
    (if indexed then RV32_IMAGE_STEPS_TAC exec [1;2;3] else ALL_TAC) THEN
    MP_TAC(SPECL [sname(n-1);src;num bytes;`B:num`;b;i] MLDSA_UNIFORM_BUFFER_BYTES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC(vsubst[dst,`p:int32`;sname(n-1),s] `old=read(memory :> bytes32 p) (s:riscvstate)`) THEN
    LABEL_TAC "candidate" cand THEN MLDSA_SIGNING_CALL_TAC ~simps:[LET_DEF;LET_END_DEF] exec "candidate"
      ([`pc:num`;`read events s`;ptr i;a] @ sp_arg @ [k;b;i;`old:int32`]) n THEN
    W(fun(_,w)->if is_eq w || is_conj w then REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) else ALL_TAC) in
  let guardstep = n+(if indexed then 2 else 1) in
  let nextstep = guardstep+(branch-guard)/4 in
  let lengthtest = eqbuf `i+1<groups` and counttest = mk_binop `(<):num->num->bool` kp `256` in
  let mathnext = prove(mk_eq(mk_icomb(`word:num->int32`,kp),vsubst[k,`k:num`]
    `if val(mld_rej_uniform_cand b i)<8380417 then word(k+1):int32 else word k`),
    REWRITE_TAC[MLDSA_UNIFORM_COUNTER_STEP] THEN COND_CASES_TAC THEN REWRITE_TAC[ADD_CLAUSES;ADD_ASSOC]) in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY ABBREV_TAC [`b=mldsa_rv32_buffer_byte B`;bind `g=mld_rej_uniform_groups 256 off b buflen`] THEN
    MP_TAC(norm(SPECL(count@[g]) MLD_REJ_UNIFORM_GROUPS)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
    SUBGOAL_THEN `0<g` ASSUME_TAC THENL [MP_TAC(norm(SPECL count MLD_REJ_UNIFORM_GROUPS_POS)) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC g (bind `pc+head:num`) (bind `pc+exit:num`) inv THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[mld_rej_uniform_list;list_of_seq;FILTER;LENGTH;num_of_wordlist;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;ENUMERATEL;APPEND;
        READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;memaccess_inbounds_def;ALL] THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      X_GEN_TAC i THEN STRIP_TAC THEN
      SUBGOAL_THEN (eqbuf `i<groups /\ off+LENGTH(mld_rej_uniform_list b i)<256`) STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      MP_TAC(norm(SPECL(count@[g;i]) MLD_REJ_UNIFORM_GROUPS_NEXT)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN (eqbuf `3*i+2<buflen /\ 4*(off+LENGTH(mld_rej_uniform_list b i))+4<=1024 /\
               4*LENGTH(mld_rej_uniform_list b i)+4<=4*(256-off)`) STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN (mk_binop `(<=):num->num->bool` kp `256`) ASSUME_TAC THENL
       [REWRITE_TAC[MLDSA_UNIFORM_COUNTER_STEP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN (eqbuf `val(word(off+LENGTH(mld_rej_uniform_list b (i+1))):int32)=off+LENGTH(mld_rej_uniform_list b (i+1)) /\
        val(word(3*(i+1)):int32)=3*(i+1) /\ (last<3*(i+1) <=> ~(i+1<groups))`) STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_SIMP_TAC[MOD_LT;ARITH_RULE(eqbuf `i<groups ==> 3*(i+1)<4294967296`);ARITH_RULE `n<=256 ==> n<4294967296`] THEN ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN (vsubst[start,`suffix:int32`;k,`k:num`;l,`l:num`]
        `nonoverlapping (suffix:int32,4*l) (word_add a (word(4*k)),4)`) ASSUME_TAC THENL
       [GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM extbase] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN candidate_tac THEN
      SUBGOAL_THEN (value_reg(sname n)) ASSUME_TAC THENL
       [REWRITE_TAC[mathnext] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN (vsubst[start,`suffix:int32`;nextl,`l:num`;sname n,s]
        `read(memory :> bytes(suffix,4*l)) s = num_of_wordlist(mld_rej_uniform_list b (i+1))`) ASSUME_TAC THENL
       [MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF](SPECL[sname n;start;b;i] MLDSA_UNIFORM_BUFFER_EXTEND)) THEN
        ASM_REWRITE_TAC[extbase] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if concl th=value_reg(sname n) then
        DISCARD_ASSUMPTIONS_TAC(fun old->is_eq(concl old) && lhs(concl old)=lhs(concl th)) THEN ASSUME_TAC th
        else failwith "next counter") THEN
      MAP_EVERY ASSUME_TAC [incr i;incr `i+1`] THEN ASM_CASES_TAC lengthtest THENL
       [ASM_CASES_TAC counttest THEN RV32_IMAGE_STEPS_TAC exec ((n+1)--nextstep) THEN
        (if branch+4=exit then ALL_TAC else W(fun (asl,_)->if exists(fun (_,th)->concl th=mk_neg counttest) asl
          then RV32_IMAGE_STEPS_TAC exec [nextstep+1] else ALL_TAC));
        RV32_IMAGE_STEPS_TAC exec ((n+1)--guardstep)] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(ptrnext @ [ENUMERATEL_ADD1;mldsa_rv32_uniform_pass_iter;LET_DEF;LET_END_DEF;
        GSYM ADD_ASSOC;ADD_CLAUSES;APPEND;GSYM APPEND_ASSOC]) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN ASM_CASES_TAC `val(mld_rej_uniform_cand b i)<8380417` THEN
      ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC WORD_RULE) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      MP_TAC(SPECL [b;num bytes;`off:num`;g] MLDSA_UNIFORM_APPEND_COUNTER) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])]);;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_1  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x7504 0x7548 840
  [`A1`,-864] `A0` `A2` `A3` `A4` `S11` `T1` [`A5`;`A6`;`A7`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_1);;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_2  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x7564 0x75a8 840
  [`A1`,-1728] `A0` `A2` `A3` `A4` `S6` `T0` [`A5`;`A6`;`A7`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_2);;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_3  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x75cc 0x7618 840
  [`A6`,0;`A1`,1;`A0`,2] `A2` `A3` `A4` `A5` `S7` `T2` [`A7`;`T0`;`T1`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_3);;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_0  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass true 0x76a4 0x7700 168
  [`T2`,0;`T3`,1;`S9`,2] `A0` `S2` `S3` `S5` `S10` `A4` [`A1`;`A2`;`A3`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_0);;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_1  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x7710 0x7754 168
  [`A1`,-864] `A0` `S2` `S3` `S5` `S11` `A6` [`A2`;`A3`;`A4`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_1);;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_2  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x7764 0x77a8 168
  [`A1`,-1728] `A0` `S2` `S3` `S5` `S6` `A5` [`A2`;`A3`;`A4`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_2);;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_3  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass false 0x77c4 0x7810 168
  [`A1`,0;`A2`,1;`A3`,2] `A0` `S2` `S3` `S5` `S7` `A7` [`A4`;`A5`;`A6`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_3);;

let MLDSA_UNIFORM_SCALAR_REFILL_BUFFER  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_pass true 0x730c 0x72f0 168
  [`S6`,0;`S3`,1;`S2`,2] `A0` `S7` `S8` `S9` `S4` `S1` [`A1`;`A2`;`A3`] MLDSA_POLY_UNIFORM_REFILL_CANDIDATE);;
