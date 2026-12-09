(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(* Project the declared signing or prefix contract. In the randomized
   postcondition the same 32-byte choice binds the result and trace. *)
let mldsa_signing_public_projection_stmt safe stmt =
  let rec outer t =
    if is_forall t then let v,b=dest_forall t in mk_forall(v,outer b)
    else if is_imp t then mk_imp(lhand t,outer(rand t))
    else let witness,t=dest_exists t in
      let args,t=strip_forall t in let e=hd args in
      let guard,run=dest_imp t in
      let op,es=strip_comb run in
      let s,pre=dest_abs(el 1 es) and _,post=dest_abs(el 2 es) in
      let pc,obs=dest_conj post in
      let seeds,obs=strip_exists obs in
      let all=conjuncts obs in
      let trace_clause t=vfree_in witness t || vfree_in e t in
      let prefix=exists (fun t->is_comb t && fst(strip_comb t)=`memaccess_inbounds:(32 address_uarch_event)list->(int32#num)list->(int32#num)list->bool`) all in
      let keep t=if not safe then not(trace_clause t)
        else if prefix then trace_clause t
        else if seeds<>[] then true
        else trace_clause t in
      let kept=filter keep all in
      if kept=[] then failwith "empty signing projection";
      let post=mk_conj(pc,list_mk_exists(seeds,list_mk_conj kept)) in
      let pre=if safe then pre else list_mk_conj(filter (fun t->not(vfree_in e t)) (conjuncts pre)) in
      let result=list_mk_forall((if safe then args else tl args),mk_imp(guard,
        list_mk_comb(op,[hd es;mk_abs(s,pre);mk_abs(s,post);el 3 es]))) in
      if safe then mk_exists(witness,result) else result in
  let projected=outer stmt in
  if frees projected<>[] || type_vars_in_term projected<>[] then failwith "open signing projection";
  projected;;

needs "lib/riscv/full.ml";;
needs "lib/riscv/relative.ml";;

let mldsa_signing_public_projection safe stmt full =
  let rec introduce th =
    let t=concl th in
    if is_forall t then let v=fst(dest_forall t) in X_GEN_TAC v THEN introduce(SPEC v th)
    else if is_imp t then DISCH_THEN(fun h->introduce(MP th h))
    else let witness,body=dest_exists t in
      X_CHOOSE_THEN witness (fun run->
        let args,_=strip_forall body in let e=hd args in
        (if safe then EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC args THEN DISCH_TAC else
         MAP_EVERY X_GEN_TAC(tl args) THEN DISCH_TAC THEN
         MATCH_MP_TAC(ISPEC `read events:riscvstate->(32 address_uarch_event)list` ENSURES_ANY_INITIAL) THEN X_GEN_TAC e) THEN
        MP_TAC(SPECL args run) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN SIMP_TAC[] THEN MESON_TAC[]) th in
  prove(stmt,introduce full);;
