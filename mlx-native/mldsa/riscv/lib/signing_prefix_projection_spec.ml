(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Project the full prefix theorem to its functional or safety contract. *)
let mldsa_prefix_public_projection_pointwise_stmt safe stmt =
  let rec outer t =
    if is_forall t then let v,b = dest_forall t in mk_forall(v,outer b)
    else if is_imp t then mk_imp(lhand t,outer(rand t))
    else
      let witness,body = dest_exists t in
      let args,body = strip_forall body in
      let e = hd args in
      let guard,run = dest_imp body in
      let op,es = strip_comb run in
      let s,pre = dest_abs(el 1 es) and _,post = dest_abs(el 2 es) in
      let pc,obs = dest_conj post in
      let seeds,obs = strip_exists obs in
      let all = conjuncts obs in
      let content_args = filter (fun v ->
        is_var v && type_of v = type_of `[]:byte list`) args in
      let trace_clause t = vfree_in witness t || vfree_in e t in
      let memory_bound t =
        is_comb t && fst(strip_comb t) =
          `memaccess_inbounds:(32 address_uarch_event)list->
             (int32#num)list->(int32#num)list->bool` in
      let keep t = if safe then trace_clause t || memory_bound t
                   else not(trace_clause t || memory_bound t) in
      let kept = filter keep all in
      if kept = [] then failwith "empty prefix projection";
      let post = mk_conj(pc,list_mk_exists(seeds,list_mk_conj kept)) in
      let pre = if safe then
        list_mk_conj(filter (fun t ->
          not (exists (fun v -> vfree_in v t) content_args)) (conjuncts pre))
        else
        list_mk_conj(filter (fun t -> not(vfree_in e t)) (conjuncts pre)) in
      let guard = if safe then
        filter (fun t ->
          not (exists (fun v -> vfree_in v t) content_args)) (conjuncts guard)
        else [guard] in
      let guard = if guard = [] then `T` else list_mk_conj guard in
      let run = list_mk_comb(op,[hd es;mk_abs(s,pre);mk_abs(s,post);el 3 es]) in
      let run = if safe && aconv guard `T` then run else mk_imp(guard,run) in
      let safe_args = filter (fun v ->
        vfree_in v guard || vfree_in v pre || vfree_in v post) args in
      let result = list_mk_forall((if safe then safe_args else tl args),run) in
      if safe then mk_exists(witness,result) else result in
  let projected = outer stmt in
  if frees projected <> [] || type_vars_in_term projected <> [] then
    failwith "open prefix projection";
  projected;;

(* The reference SAFE interface fixes one trace function before quantifying
   the public call arguments.  The pointwise projection above gives one delta
   for each such argument tuple; Skolemization turns those deltas into that
   function without making the trace depend on the initial machine state. *)
let mldsa_prefix_public_projection_stmt safe stmt =
  let pointwise = mldsa_prefix_public_projection_pointwise_stmt safe stmt in
  if not safe then pointwise else
  let rec outer_vars t vs =
    if is_forall t && mem (name_of(fst(dest_forall t))) ["mc";"ea";"el";"ev"]
    then let v,b=dest_forall t in outer_vars b (vs@[v])
    else t,vs in
  let t,vs=outer_vars pointwise [] in
  let contract,body=dest_imp t in
  let public_args,body=strip_forall body in
  let domain,body=dest_imp body in
  let delta,body=dest_exists body in
  let rest_args,run=strip_forall body in
  let mc = find (fun v -> is_var v && name_of v = "mc") vs in
  let rec add_memcpy args = match args with
    | v::tail when name_of v = "pc" -> mc::v::tail
    | v::tail -> v::add_memcpy tail
    | [] -> failwith "missing pc in prefix arguments" in
  let trace_args = add_memcpy public_args in
  let fe_ty=itlist (fun v ty -> mk_fun_ty (type_of v) ty)
                    trace_args (type_of delta) in
  let fe=mk_var("f_events",fe_ty) in
  let delta_app=list_mk_comb(fe,trace_args) in
  let run=vsubst [delta_app,delta] run in
  let e=hd rest_args and addrs=tl rest_args in
  let body=list_mk_forall (e::public_args@addrs,
             mk_imp(domain,run)) in
  let result=list_mk_forall(vs,mk_imp(contract,mk_exists(fe,body))) in
  if frees result<>[] || type_vars_in_term result<>[] then
    failwith "open public prefix SAFE projection";
  result;;
