(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_valid_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;

(* The SAFE projection keeps the return status and recovers the private
   message from the initial coins buffer. Only ek is an input to its trace. *)

let ENC_DERAND_SAFE_RULE full =
  let outer,body = strip_forall(concl full) in
  let libs,ex = dest_imp body in
  let f,inner = dest_exists ex in
  let args,imp = strip_forall inner in
  let cond,ens = dest_imp imp in
  let h,fields = strip_comb ens in
  let s,p = dest_abs(el 1 fields) and t,q = dest_abs(el 2 fields) in
  let m = `m:byte list` in
  let drop_m tm = list_mk_conj(filter (fun c -> not(free_in m c)) (conjuncts tm)) in
  let claim = list_mk_comb(h,[hd fields; mk_abs(s,drop_m p); mk_abs(t,drop_m q);last fields]) in
  let inner = list_mk_forall(subtract args [m],mk_imp(drop_m cond,claim)) in
  let goal = list_mk_forall(outer,mk_imp(libs,mk_exists(f,inner))) in
  let bytes = prove
   (`!a (s:riscvstate). num_of_bytelist(bytelist_of_num 32 (read(memory :> bytes(a,32)) s)) =
                         read(memory :> bytes(a,32)) s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM; READ_COMPONENT_COMPOSE] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[READ_BYTES_BOUND_ALT]) in
  prove(goal, MAP_EVERY X_GEN_TAC outer THEN DISCH_THEN(fun lib ->
    let th = MP (SPECL outer full) lib in
    let trace,_ = dest_exists(concl th) in
    X_CHOOSE_THEN trace (fun call ->
      EXISTS_TAC trace THEN MAP_EVERY X_GEN_TAC (subtract args [m]) THEN STRIP_TAC THEN
      REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:riscvstate` THEN STRIP_TAC THEN
      let msg = `bytelist_of_num 32 (read(memory :> bytes(coins,32)) s0)` in
      MP_TAC(SPECL (map (fun x -> if x=m then msg else x) args) call) THEN
      ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM] THEN REWRITE_TAC[ensures] THEN
      DISCH_THEN(MP_TAC o SPEC `s0:riscvstate`) THEN
      ASM_SIMP_TAC[bytes] THEN MATCH_MP_TAC RISCV_EVENTUALLY_MONO_AT THEN SIMP_TAC[]) th));;
