(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/signing_prefix_projection_spec.ml";;
needs "lib/riscv/full.ml";;

(* This projection is independent of a particular image: it follows from
   the FULL state relation and the public statement's selected fields. *)
let mldsa_signing_public_projection safe stmt full =
  let rec introduce th =
    let t=concl th in
    if is_forall t then let v=fst(dest_forall t) in
      X_GEN_TAC v THEN introduce(SPEC v th)
    else if is_imp t then DISCH_THEN(fun h->introduce(MP th h))
    else let witness,body=dest_exists t in
      X_CHOOSE_THEN witness (fun run->
        let args,_=strip_forall body and e=hd(fst(strip_forall body)) in
        (if safe then EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC args THEN DISCH_TAC
         else MAP_EVERY X_GEN_TAC(tl args) THEN DISCH_TAC THEN
           MATCH_MP_TAC(ISPEC
             `read events:riscvstate->(32 address_uarch_event)list`
             ENSURES_ANY_INITIAL) THEN X_GEN_TAC e) THEN
        MP_TAC(SPECL args run) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
        SIMP_TAC[] THEN MESON_TAC[]) th in
  prove(stmt,introduce full);;

let PREFIX_ENSURES_EXISTS_INITIAL = prove
 (`!step G P Q C.
      (!x y. G x y ==> ensures step (\s. P x y s) Q C)
      ==> ensures step (\s. ?x y. G x y /\ P x y s) Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let PREFIX_BYTELIST_READ = prove
 (`!a n (s:riscvstate).
     num_of_bytelist(bytelist_of_num n (read (memory :> bytes(a,n)) s)) =
     read (memory :> bytes(a,n)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[READ_BYTES_BOUND_ALT]);;

(* Lift a pointwise trace witness to one function of all public arguments.
   Prove this at the predicate level so MESON never searches through a large
   concrete machine-code postcondition. *)
let mldsa_prefix_skolem_lift args delta head rest extra extra_pos =
  let vars = map (fun v -> genvar (type_of v)) args in
  let hvar = genvar (type_of head) in
  let zvars = map (fun v -> genvar (type_of v)) rest in
  let u = genvar (type_of extra) in
  let insert n x xs =
    let rec go n = function
      | ys when n = 0 -> x::ys
      | y::ys -> y::go (n-1) ys
      | [] -> [x] in go n xs in
  let remove n xs =
    let rec go n = function
      | [] -> []
      | _::ys when n = 0 -> ys
      | y::ys -> y::go (n-1) ys in go n xs in
  let trace_types = insert extra_pos (type_of u) (map type_of vars) in
  let fvars = map genvar trace_types in
  let fargs = insert extra_pos u vars in
  let choice_vars = remove extra_pos fvars in
  let d = genvar (itlist (fun v ty -> mk_fun_ty (type_of v) ty) vars bool_ty) in
  let pty = itlist (fun v ty -> mk_fun_ty (type_of v) ty)
      (vars @ [genvar (type_of delta);hvar] @ zvars) bool_ty in
  let p = genvar pty and w = genvar (type_of delta) in
  let fty = itlist (fun ty res -> mk_fun_ty ty res)
      trace_types (type_of delta) in
  let f = genvar fty in
  let dapp = list_mk_comb(d,vars) in
  let papp w' = list_mk_comb(p,vars @ [w';hvar] @ zvars) in
  let pointwise = list_mk_forall(vars,
      mk_imp(dapp,mk_exists(w,list_mk_forall(hvar::zvars,papp w)))) in
  let lifted = mk_exists(f,list_mk_forall(hvar::vars @ zvars,
      mk_imp(dapp,papp(list_mk_comb(f,fargs))))) in
  let q = mk_abs(w,list_mk_forall(hvar::zvars,papp w)) in
  let qchoice = mk_abs(w,list_mk_forall(hvar::zvars,
      list_mk_comb(p,choice_vars @ [w;hvar] @ zvars))) in
  let choice = list_mk_abs(fvars,mk_select(w,list_mk_comb(qchoice,[w]))) in
  let select_ax = INST_TYPE
    (type_match (type_of(fst(dest_forall(concl SELECT_AX)))) (type_of q) [])
    SELECT_AX in
  prove(list_mk_forall([d;p;u],mk_imp(pointwise,lifted)),
    REPEAT GEN_TAC THEN DISCH_THEN(fun hyp ->
      EXISTS_TAC choice THEN
      MAP_EVERY X_GEN_TAC (hvar::vars @ zvars) THEN DISCH_TAC THEN
      BETA_TAC THEN
      MP_TAC(SPECL vars hyp) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun ex -> CHOOSE_THEN (fun wit ->
        ACCEPT_TAC(SPECL (hvar::zvars)
          (MATCH_MP (BETA_RULE(SPECL [q;w] select_ax)) wit))) ex)));;

let mldsa_prefix_public_projection_pointwise safe stmt full =
  if not safe then
    mldsa_signing_public_projection false stmt full
  else
    let rec leading t vars imps =
      if is_forall t then
        let v,b = dest_forall t in leading b (vars@[v]) imps
      else if is_imp t then
        let a,b = dest_imp t in leading b vars (imps@[a])
      else t,vars,imps in
    let rec specialize_outer th =
      let c = concl th in
      if is_forall c then
        let v,_ = dest_forall c in specialize_outer(SPEC v th)
      else if is_imp c then
        let a,_ = dest_imp c in specialize_outer(MATCH_MP th (ASSUME a))
      else th in
    let full_inst = specialize_outer full in
    let rec introduce_outer t =
      if is_forall t then
        let v,b = dest_forall t in X_GEN_TAC v THEN introduce_outer b
      else if is_imp t then
        let _,b = dest_imp t in DISCH_TAC THEN introduce_outer b
      else ALL_TAC in
    let full_outer,outer_args,outer_imps = leading (concl full) [] [] in
    let delta,full_body = dest_exists full_outer in
    let full_args,full_run = strip_forall full_body in
    let guard,full_run = dest_imp full_run in
    let step,full_pre,full_post,frame =
      match snd(strip_comb full_run) with
      | [step;pre;post;frame] -> step,pre,post,frame
      | _ -> failwith "expected full prefix ensures" in
    let full_state,full_pre_body = dest_abs full_pre in
    let stmt_outer,stmt_args,outer_imps' = leading stmt [] [] in
    let delta',stmt_body = dest_exists stmt_outer in
    let stmt_args',stmt_run = strip_forall stmt_body in
    let safe_step,safe_pre,safe_post,safe_frame =
      match snd(strip_comb stmt_run) with
      | [step;pre;post;frame] -> step,pre,post,frame
      | _ -> failwith "expected safe prefix ensures" in
    let safe_state,safe_pre_body = dest_abs safe_pre in
    let safe_state',safe_post_body = dest_abs safe_post in
    let cl = el 1 full_args and pl = el 2 full_args in
    let e = hd stmt_args' in
    let addr_memset = el 1 stmt_args' and addr_randombytes = el 2 stmt_args' in
    let ctx = find (fun v -> is_var v && name_of v = "ctx") stmt_args in
    let ctxlen = find (fun v -> is_var v && name_of v = "ctxlen") stmt_args in
    let ph = find (fun v -> is_var v && name_of v = "ph") stmt_args in
    let phlen = find (fun v -> is_var v && name_of v = "phlen") stmt_args in
    let s = `s:riscvstate` in
    let ctx_read = vsubst [ctx,`ctx:int32`;ctxlen,`ctxlen:num`;s,`s:riscvstate`]
      `read (memory :> bytes(ctx,ctxlen)) s` in
    let ph_read = vsubst [ph,`ph:int32`;phlen,`phlen:num`;s,`s:riscvstate`]
      `read (memory :> bytes(ph,phlen)) s` in
    let ctx_list = list_mk_comb(`bytelist_of_num`,[ctxlen;ctx_read]) in
    let ph_list = list_mk_comb(`bytelist_of_num`,[phlen;ph_read]) in
    let pre_full = vsubst [full_state,s] full_pre_body in
    let pre_exist = list_mk_exists([cl;pl],mk_conj(guard,pre_full)) in
    let pre_exists_abs = mk_abs(s,pre_exist) in
    let safe_pre_abs = mk_abs(safe_state,safe_pre_body) in
    let q_safe = mk_abs(safe_state',safe_post_body) in
    let prove_existential_ensures full_body_th = fun (asl,w) ->
      let cl',w' = dest_forall w in
      let pl',_ = dest_forall w' in
      (X_GEN_TAC cl' THEN X_GEN_TAC pl' THEN DISCH_TAC THEN
       MP_TAC(SPECL [e;cl';pl';addr_memset;addr_randombytes] full_body_th) THEN
       ASM_REWRITE_TAC[] THEN
       DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
       SIMP_TAC[] THEN MESON_TAC[]) (asl,w) in
    let tactic =
      introduce_outer stmt THEN MP_TAC full_inst THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN delta (fun full_body_th ->
        EXISTS_TAC delta THEN MAP_EVERY X_GEN_TAC stmt_args' THEN
      MATCH_MP_TAC (ISPECL [pre_exists_abs;safe_pre_abs;frame;q_safe;q_safe]
          ENSURES_PREPOSTCONDITION_THM) THEN
        REPEAT CONJ_TAC THENL
         [X_GEN_TAC s THEN BETA_TAC THEN STRIP_TAC THEN
          EXISTS_TAC ctx_list THEN EXISTS_TAC ph_list THEN
          REWRITE_TAC[LENGTH_BYTELIST_OF_NUM] THEN
          REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[PREFIX_BYTELIST_READ];
          REPEAT GEN_TAC THEN ASM_MESON_TAC[];
          MATCH_MP_TAC PREFIX_ENSURES_EXISTS_INITIAL THEN
          prove_existential_ensures full_body_th])) in
    prove(stmt,tactic);;

let mldsa_prefix_public_projection safe stmt full =
  if not safe then
    mldsa_prefix_public_projection_pointwise false stmt full
  else
    let pointwise_stmt =
      mldsa_prefix_public_projection_pointwise_stmt true (concl full) in
    let pointwise = mldsa_prefix_public_projection_pointwise true
      pointwise_stmt full in
    let rec split_outer t =
      if is_forall t && mem (name_of(fst(dest_forall t))) ["mc";"ea";"el";"ev"]
      then let v,b=dest_forall t in split_outer b
      else if is_imp t then let a,b=dest_imp t in a,b
      else failwith "expected external prefix contract" in
    let contract,pbody = split_outer pointwise_stmt in
    let args,body = strip_forall pbody in
    let domain,body = dest_imp body in
    let delta,body = dest_exists body in
    let rest,run = strip_forall body in
    let d = list_mk_abs(args,domain) in
    let head = hd rest and tail = tl rest in
    let p = list_mk_abs(args @ [delta;head] @ tail,run) in
    let rec outer_mc t =
      if is_forall t then
        let v,b=dest_forall t in
        if name_of v = "mc" then v else outer_mc b
      else failwith "missing external memcpy argument" in
    let mc = outer_mc pointwise_stmt in
    let rec pc_position n = function
      | v::_ when name_of v = "pc" -> n
      | _::vs -> pc_position (n+1) vs
      | [] -> failwith "missing pc in prefix arguments" in
    let extra_pos = pc_position 0 args in
    let lift = mldsa_prefix_skolem_lift args delta head tail mc extra_pos in
    let rec introduce t =
      if is_forall t then
        let v,b=dest_forall t in X_GEN_TAC v THEN introduce b
      else if is_imp t then
        DISCH_TAC THEN introduce(rand t)
      else ALL_TAC in
    let rec specialize_outer th =
      let c=concl th in
      if is_forall c &&
         mem (name_of(fst(dest_forall c))) ["mc";"ea";"el";"ev"] then
        let v,_=dest_forall c in specialize_outer(SPEC v th)
      else if is_imp c && aconv (lhand c) contract then
        MATCH_MP th (ASSUME(lhand c))
      else th in
    let specialized = specialize_outer pointwise in
    let tactic =
      introduce stmt THEN
      MATCH_MP_TAC (BETA_RULE(ISPECL [d;p;mc] lift)) THEN
      ACCEPT_TAC specialized in
    prove(stmt,tactic);;
