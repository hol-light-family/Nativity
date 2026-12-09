(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccakf1600_pair_slice_spec.ml";;
needs "common/keccak_bitblast.ml";;
needs "lib/riscv/steps.ml";;

let rv32_keccak_inputs = map (fun n -> mk_var("lane" ^ string_of_int n,`:int64`)) (0--24);;
let rv32_keccak_round_terms rc lanes =
  let tm = list_mk_comb(`keccak_round`,[rc;mk_list(lanes,`:int64`)]) in
  let th = (REWRITE_CONV[keccak_round; LET_DEF; LET_END_DEF] THENC
            ONCE_DEPTH_CONV EL_CONV) tm in
  dest_list(rhs(concl th));;

let rv32_keccak_first = rv32_keccak_round_terms `rc0:int64` rv32_keccak_inputs;;
let rv32_keccak_middle = map (fun j -> mk_var("mid" ^ string_of_int j,`:int64`)) (0--24);;
let rv32_keccak_middle_steps = [475,`A5`,8; 487,`A2`,9; 492,`A2`,1; 497,`A2`,0;
   501,`A2`,2; 505,`A2`,3; 507,`A2`,5; 509,`A2`,4;
   511,`A2`,6; 513,`A2`,7; 521,`A2`,10; 528,`A4`,12;
   537,`A4`,11; 545,`A4`,13; 549,`A4`,14; 553,`A4`,15;
   555,`A4`,17; 557,`A3`,16; 559,`A3`,19; 561,`A2`,18;
   569,`A2`,21; 576,`A4`,23; 583,`S8`,20; 590,`A4`,22;
   594,`A4`,25; 598,`S9`,24; 600,`A3`,27; 602,`S11`,26;
   604,`A1`,28; 606,`RA`,29; 614,`S5`,30; 621,`S7`,32;
   629,`S0`,31; 635,`S1`,33; 639,`S3`,34; 643,`S2`,35;
   645,`A2`,36; 647,`A2`,37; 649,`S4`,39; 651,`S6`,38;
   661,`T2`,41; 668,`T3`,43; 678,`A4`,40; 686,`T1`,42;
   690,`A6`,44; 694,`T4`,45; 695,`A7`,47; 697,`A3`,46;
   699,`S10`,48; 700,`T0`,49];;
let RV32_KECCAK_MIDDLE_TAC = MAP_EVERY (fun (e,t) -> ABBREV_TAC(mk_eq(e,t)))
  (zip rv32_keccak_middle rv32_keccak_first);;
let RV32_KECCAK_HALF_TAC n reg h = W(fun (asl,w) ->
  let c = list_mk_icomb "read" [reg;rand w] in
  let j = h / 2 and k = h mod 2 in
  let expected = el j rv32_keccak_first and abbrev = el j rv32_keccak_middle in
  let half v = rv32_keccak_half v k in
  let actual = find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = c) asl |> snd in
  let eqth = prove(mk_eq(rhs(concl actual),half expected),KECCAK_BITBLAST_TAC) in
  let abs = ASSUME (mk_eq(expected,abbrev)) in
  let fold = AP_TERM (mk_abs(`v:int64`,half `v:int64`)) abs |> BETA_RULE in
  FIRST_X_ASSUM (fun th -> if concl th = concl actual then
      ASSUME_TAC(TRANS th (TRANS eqth fold)) else failwith "other half"));;
let RV32_KECCAK_PAIR_STEPS lo hi =
  MAP_EVERY (fun n -> RV32_IMAGE_STEPS_TAC RV32_KECCAK_PAIR_EXEC [n] THEN
    match filter (fun (i,_,_) -> i = n) rv32_keccak_middle_steps with
    | [_,reg,h] -> RV32_KECCAK_HALF_TAC n reg h
    | [] -> ALL_TAC
    | _ -> failwith "duplicate half-lane step") (lo--hi);;
let RV32_KECCAK_RC_ADDRS = map (fun n ->
  let t = subst [mk_small_numeral n,`n:num`] `word_sub (rc:int32) (word n)` in
  (REWR_CONV (WORD_RULE `word_sub x y = word_add x (word_neg y)`) THENC RAND_CONV WORD_REDUCE_CONV) t) [4;8];;

let RV32_KECCAK_PAIR_INIT_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun j -> ABBREV_TAC(mk_eq(el j rv32_keccak_inputs,
    list_mk_comb(`EL:num->int64 list->int64`,[mk_small_numeral j;`A:int64 list`])))) (0--24) THEN
  SUBGOAL_THEN (mk_eq(`A:int64 list`,mk_list(rv32_keccak_inputs,`:int64`))) SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [LIST_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV LENGTH_CONV) THEN REWRITE_TAC[] THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th -> let th' = GEN_REWRITE_RULE I [rv32_keccak_pair_lanes] th in
    MAP_EVERY (ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV EL_CONV)) (CONJUNCTS th')) THEN
  MAP_EVERY (fun addr -> SUBGOAL_THEN
    (list_mk_icomb "nonoverlapping" [`sp:int32,236`;mk_pair(addr,`4`)]) ASSUME_TAC THENL
    [NONOVERLAPPING_TAC;ALL_TAC])
    [`rc:int32`; `word_add rc (word 4):int32`; `word_sub rc (word 8):int32`; `word_sub rc (word 4):int32`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE RV32_KECCAK_RC_ADDRS);;

let rv32_keccak_round_conv tm =
  (REWRITE_CONV[keccak_round; LET_DEF; LET_END_DEF] THENC ONCE_DEPTH_CONV EL_CONV) tm;;
let RV32_KECCAK_PAIR_FINAL_TAC = W(fun (asl,w) ->
  let first = list_mk_comb(`keccak_round`,[`rc0:int64`;mk_list(rv32_keccak_inputs,`:int64`)]) in
  let defs = map2 (fun e m -> ASSUME(mk_eq(e,m))) rv32_keccak_first rv32_keccak_middle in
  let first_th = CONV_RULE (RAND_CONV(REWRITE_CONV defs)) (rv32_keccak_round_conv first) in
  let second = list_mk_comb(`keccak_round`,[`rc1:int64`;rhs(concl first_th)]) in
  let second_th = rv32_keccak_round_conv second in
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[first_th;second_th; rv32_keccak_pair_lanes; rv32_keccak_pair_trace; APPEND; WORD_ADD_0] THEN
  CONV_TAC (ONCE_DEPTH_CONV EL_CONV) THEN REPEAT CONJ_TAC THEN KECCAK_BITBLAST_TAC);;

(* Check each 32-bit half when the first round produces it. Naming the 25
   intermediate lanes keeps the bit equalities for the second round small. *)
let RV32_KECCAK_PAIR_SLICE = prove
 (RV32_KECCAK_PAIR_SLICE_STMT,
  RV32_KECCAK_PAIR_INIT_TAC THEN
  RV32_IMAGE_STEPS_TAC RV32_KECCAK_PAIR_EXEC (1--474) THEN
  RV32_KECCAK_MIDDLE_TAC THEN RV32_KECCAK_PAIR_STEPS 475 700 THEN
  RV32_IMAGE_STEPS_TAC RV32_KECCAK_PAIR_EXEC (701--1352) THEN
  RV32_KECCAK_PAIR_FINAL_TAC);;
