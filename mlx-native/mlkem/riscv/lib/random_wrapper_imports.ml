(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/random_wrapper_projection.ml";;

let rv32_correct_contract name full =
  let args,eq = strip_forall(concl full) in let lhs,rhs = dest_eq eq in
  let fn,params = strip_comb lhs in
  new_definition(list_mk_forall(args,mk_eq(list_mk_comb(mk_var(name,type_of fn),params),
                                          rv32_wrapper_observation false rhs)));;

let RV32_FUNCTIONAL_IMPORTS_TAC callee extra =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(fun th -> let t = REWRITE_RULE[callee] th in
     if is_forall(concl t) then LABEL_TAC "derand" t else fail()) THEN
  MAP_EVERY (fun (lab,th) -> FIRST_ASSUM(LABEL_TAC lab o MATCH_MP (SPEC_ALL th))) extra;;

let rv32_api_safe_observation omitted select ex =
  let f,inner = dest_exists ex in let args,b = strip_forall inner in
  let req,ens = dest_imp b in
  let head,step,pre,post,frame = match strip_comb ens with
    | h,[a;b;c;d] -> h,a,b,c,d | _ -> failwith "expected ensures" in
  let s,p = dest_abs pre and t,q = dest_abs post in
  let keep tm = not(exists (fun v -> free_in v tm) omitted) in
  let all = List.filter keep in
  let claim = list_mk_comb(head,[step;mk_abs(s,list_mk_conj(all(conjuncts p)));
                                        mk_abs(t,list_mk_conj(select t (conjuncts q)));frame]) in
  mk_exists(f,list_mk_forall(all args,mk_imp(list_mk_conj(all(conjuncts req)),claim)));;

let rv32_api_safe_definition name full omitted select =
  let args,eq = strip_forall(concl full) in let lhs,rhs = dest_eq eq in
  let fn,params = strip_comb lhs in
  new_definition(list_mk_forall(args,mk_eq(list_mk_comb(mk_var(name,type_of fn),params),
    rv32_api_safe_observation omitted select rhs)));;

let RV32_KEYPAIR_DERAND_SAFE_OBSERVATION k =
  let n = mk_small_numeral in
  let source = vsubst[n k,`k:num`] `num_of_bytelist(FST(mlkem_g(APPEND d [word k])))` in
  let suffix s = vsubst[n(384*k),`pre:num`;s,`s:riscvstate`]
                    `read(memory :> bytes(word_add pk (word pre),32)) s` in
  rv32_api_safe_observation [`z:byte list`] (fun s q ->
    [hd q;el 1 q;mk_eq(suffix s,source);subst[source,suffix s] (last q)]);;

let RV32_RANDOM_SAFE_OBSERVATION = rv32_api_safe_observation [] (fun _ q -> [hd q;last q]);;
