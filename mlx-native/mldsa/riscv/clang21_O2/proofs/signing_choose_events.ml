(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(* Choose the callee's trace after the external regions and public inputs
   have been fixed, before the remaining inputs and incoming event list. *)
let mldsa_signing_choose_events name full =
  let extvars,imp=strip_forall(concl full) in let ext,body=dest_imp imp in
  let args,imp=strip_forall body in let layout,exist=dest_imp imp in
  let all=extvars@args and select=mk_select(dest_exists exist) in
  let ty=itlist (mk_fun_ty o type_of) all (type_of select) in
  let op=try mk_mconst(name,ty) with Failure _->mk_var(name,ty) in
  let def=new_definition(mk_eq(list_mk_comb(op,all),select)) in
  let run=MP (SPECL args (MP (SPECL extvars full) (ASSUME ext))) (ASSUME layout) in
  def,GENL extvars (DISCH ext (GENL args (DISCH layout (REWRITE_RULE[GSYM def] (SELECT_RULE run)))));;
