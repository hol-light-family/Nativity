(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_wrapper_spec.ml";;

(* The ABI wrapper and deterministic entry share the same stack depth.
   Expose the external implementations in both public contracts. *)
let mldsa_rv32_keypair_public_spec internal level k l pklen sklen entry core depth =
  let template=mldsa_keypair_instance level k l pklen sklen entry core in
  let _,body=strip_forall template in
  let ante,whole=dest_imp(vsubst[mk_small_numeral depth,`depth:num`] body) in
  let det,rng=dest_conj ante in
  let trace,tbody=dest_exists(if internal then det else whole) in
  let args,guarded=strip_forall tbody in
  let guard,run=dest_imp guarded in
  let fn,ens=strip_comb run in let s,pre=dest_abs(el 1 ens) and _,post=dest_abs(el 2 ens) in
  let pc,rest=dest_conj post in
  let post=if internal then mk_conj(pc,mk_conj(`C_RETURN s=word 0`,rest)) else post in
  let ext=`memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let ext=if internal then ext else mk_conj(ext,rng) in
  let vars=[`mc:int32`;`mf:int32`;`mr:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let bind body=list_mk_forall(vars,mk_imp(ext,body)) in
  let execution args pre post=list_mk_forall(args,mk_imp(guard,list_mk_comb(fn,[hd ens;mk_abs(s,pre);mk_abs(s,post);el 3 ens]))) in
  let project safe =
    let seed,cs=if internal then None,conjuncts rest else let x,b=dest_exists rest in Some x,conjuncts b in
    let cs=if safe then
      if internal then [last cs] else
      (* Use the same seed for the packed secret key and the trace. *)
      let _,success=dest_disj(el 1 cs) in
      let ok,keys=dest_conj success in
      let _,secret_key=dest_conj keys in
      [hd cs;mk_imp(ok,secret_key);last cs]
    else
      (if internal then [`C_RETURN s=word 0`] else []) @ butlast cs in
    let projected=list_mk_conj cs in
    mk_conj(pc,match seed with None->projected | Some x->mk_exists(x,projected)) in
  let full=bind(mk_exists(trace,execution args pre post)) in
  let correct=bind(execution(tl args)(list_mk_conj(butlast(conjuncts pre)))(project false)) in
  let safe=bind(mk_exists(trace,execution args pre (project true))) in
  let ()=if exists(fun t->frees t<>[] || type_vars_in_term t<>[])[full;correct;safe] then failwith "open keypair public interface" in
  full,correct,safe;;
