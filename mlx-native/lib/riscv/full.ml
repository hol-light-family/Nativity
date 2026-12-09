(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/consttime.ml";;

(* Project a FULL contract onto its functional result or its public trace.
   SAFE may omit numeric memory reads and functions of array indices that
   the FULL precondition binds. Instantiate them from the initial state. *)

let RISCV_EVENTUALLY_MONO_AT = prove
 (`!(step:A->A->bool) P Q s0.
       (!s. P s ==> Q s) ==> eventually step P s0 ==> eventually step Q s0`,
  MESON_TAC[EVENTUALLY_MONO]);;

let RISCV_CORRECT_OF_FULL_TAC fullth =
  let fv,fbody = dest_exists(concl fullth) in
  let ev,fvs = match fst(strip_forall fbody) with
                 ev::fvs -> ev,fvs
               | [] -> failwith "CORRECT_OF_FULL_TAC" in
  X_CHOOSE_THEN fv (fun th ->
    W(fun (asl,w) ->
      let vs = fst(strip_forall w) in
      let arg v =
        try find (fun u -> name_of u = name_of v) vs
        with Failure _ -> failwith("CORRECT_OF_FULL_TAC: "^name_of v) in
      MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
      MATCH_MP_TAC (ISPEC `read events:riscvstate->(32 address_uarch_event)list` ENSURES_ANY_INITIAL) THEN X_GEN_TAC ev THEN
      MP_TAC(SPECL (ev::map arg fvs) th) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
      SIMP_TAC[])) fullth;;

let RISCV_SAFE_OF_FULL_TAC ?(witnesses=[]) ?(rewrites=[]) fullth =
  let fv,fbody = dest_exists(concl fullth) in
  let s0 = `s0:riscvstate` in
  let witness ghost pre =
    let sv,body = dest_abs pre in
    let c = find (fun c -> free_in ghost c) (conjuncts body) in
    if is_forall c then
      let iv,b = dest_forall c in
      let l = lhs(snd(dest_imp b)) in
      mk_abs(iv,vsubst [s0,sv] l)
    else vsubst [s0,sv] (lhs c) in
  X_CHOOSE_THEN fv (fun th ->
    EXISTS_TAC fv THEN
    W(fun (asl,w) ->
      let vs = fst(strip_forall w) in
      let fvs = fst(strip_forall fbody) in
      let ghosts = filter (fun v ->
        not(exists (fun u -> name_of u = name_of v) vs)) fvs in
      let arg v =
        try find (fun u -> name_of u = name_of v) vs with Failure _ -> v in
      let sth = SPECL (map arg fvs) th in
      let ens = if is_imp(concl sth) then rand(concl sth) else concl sth in
      let pre = rand(rator(rator ens)) in
      let ws = map (fun g ->
        (try assoc g witnesses with Failure _ -> witness g pre),g) ghosts in
      MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
      REWRITE_TAC[ensures] THEN X_GEN_TAC s0 THEN DISCH_TAC THEN
      MP_TAC(INST ws sth) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC s0) THEN
      ASM_REWRITE_TAC rewrites THEN
      MATCH_MP_TAC RISCV_EVENTUALLY_MONO_AT THEN SIMP_TAC[])) fullth;;
