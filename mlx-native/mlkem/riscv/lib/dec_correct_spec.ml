(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/mlkem_native_libc_full.ml";;

type dec_proof_kind = Dec_functional | Dec_safety | Dec_joint;;

(* The functional claims use the functional import contracts and omit the
   trace. The machine entry, memory inputs, output and frame are retained. *)

let dec_correct_stmt joint =
  let outer,body = strip_forall joint in
  let imports,ex = dest_imp body in
  let _,all = dest_exists ex in
  let args,imp = strip_forall (rhs(concl(DEPTH_CONV let_CONV all))) in
  let domain,ens = dest_imp imp in
  let omit remove x =
    let s,p = dest_abs x in
    let selected,retained = partition remove (conjuncts p) in
    if length selected <> 1 then failwith "Expected exactly one event clause";
    mk_abs(s,list_mk_conj retained) in
  let event = hd args in
  let claim = match strip_comb ens with
    | h,[step;pre;post;frame] ->
        let pre' = omit (fun t -> is_eq t && rhs t = event) pre
        and post' = omit (free_in event) post in
        list_mk_comb(h,[step;pre';post';frame])
    | _ -> failwith "Expected an ensures conclusion" in
  let imports = subst [`memset_contract`,`memset_safety_contract`;`memset_contract`,`memset_full_contract`;
                       `memcpy_contract`,`memcpy_full_contract`] imports in
  let stmt = list_mk_forall(outer,mk_imp(imports,list_mk_forall(tl args,mk_imp(domain,claim)))) in
  if frees stmt <> [] || type_vars_in_term stmt <> [] then failwith "Open functional statement";
  stmt;;

(* Safety-only memcpy fixes the events and writable region. Its destination
   bytes are unconstrained, so callers cannot reuse the functional result. *)

let dec_safe_stmt joint hidden postcondition =
  let outer,body = strip_forall joint in
  let imports,ex = dest_imp body in
  let f,all = dest_exists ex in
  let args,imp = strip_forall(rhs(concl(DEPTH_CONV let_CONV all))) in
  let hidden = map(fun name -> find(fun v -> name_of v=name) args) hidden in
  let visible t = not(exists(fun v->free_in v t) hidden) in
  let side,ens = dest_imp imp in
  let claim = match strip_comb ens with
    | h,[step;pre;post;frame] ->
      let s,p = dest_abs pre and t,q = dest_abs post in
      let pre' = mk_abs(s,list_mk_conj(filter visible (conjuncts p))) in
      list_mk_comb(h,[step;pre';mk_abs(t,list_mk_conj(postcondition (conjuncts q)));frame])
    | _ -> failwith "Expected an ensures conclusion" in
  let imports = subst [`memcpy_safety_contract`,`memcpy_full_contract`] imports in
  let stmt = list_mk_forall(outer,mk_imp(imports,mk_exists(f,list_mk_forall(subtract args hidden,
    mk_imp(list_mk_conj(filter visible(conjuncts side)),claim))))) in
  if frees stmt <> [] || type_vars_in_term stmt <> [] then failwith "Open safety statement";
  stmt;;
