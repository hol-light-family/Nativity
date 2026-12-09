(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/full.ml";;
needs "mlkem/lib/mlkem_native_fips203_terminates.ml";;

(* Project a joint public wrapper theorem onto its functional postcondition
   or its trace. Keep the same call premises and frame. In the functional
   projection the generic FULL tactic supplies the initial event list. *)

let rv32_wrapper_observation safe ex =
  let f,inner = dest_exists ex in
  let args,imp = strip_forall inner in
  let conditions,ens = dest_imp imp in
  let head,step,pre,post,frame = match strip_comb ens with
    | h,[a;b;c;d] -> h,a,b,c,d | _ -> failwith "expected ensures" in
  let s,p = dest_abs pre and t,q = dest_abs post in
  let entry = conjuncts p and exit = conjuncts q in
  let pre' = if safe then pre else mk_abs(s,list_mk_conj(butlast entry))
  and post' = mk_abs(t,list_mk_conj(if safe then [hd exit;last exit] else butlast exit)) in
  let claim = list_mk_forall((if safe then args else tl args),
    mk_imp(conditions,list_mk_comb(head,[step;pre';post';frame]))) in
  if safe then mk_exists(f,claim) else claim;;

let RV32_WRAPPER_PROJECT safe full =
  let outer,body = strip_forall(concl full) in
  let calls,ex = dest_imp body in
  let goal = list_mk_forall(outer,mk_imp(calls,rv32_wrapper_observation safe ex)) in
  prove(goal, MAP_EVERY X_GEN_TAC outer THEN DISCH_THEN(fun h ->
    let th = MP (SPECL outer full) h in
    if safe then RISCV_SAFE_OF_FULL_TAC th else RISCV_CORRECT_OF_FULL_TAC th));;
