(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/basemul_pair_spec.ml";;
needs "mlkem/riscv/lib/ntt_loop.ml";;
needs "lib/riscv/event_bounds.ml";;


needs "mlkem/riscv/lib/basemul_loop.ml";;

let rv32_basemul_bind k i =
  let shift p n = rv32_basemul_shift p n i,p in
  [shift `a:int32` 4;shift `b:int32` 4;shift `c:int32` 2;shift `d:int32` 4;
   mk_comb(mk_comb(`rv32_basemul_slice`,`x:num->int16`),i),`x:num->int16`;
   mk_comb(mk_comb(`rv32_basemul_slice`,`y:num->int16`),i),`y:num->int16`;
   vsubst[i,`i:num`] `\j. (z:num->int16)(128*j+i)`,`z:num->int16`;
   vsubst[i,`i:num`] `word(4*i):int32`,`off:int32`;
   rv32_basemul_at `a:int32` (if k=2 then 1024 else 1536),`stop:int32`];;

let rv32_basemul_progress k =
  let next = vsubst(rv32_basemul_bind k `i:num`) (rv32_basemul_again k) in
  prove(mk_imp(`i<128`,mk_eq(next,`i+1<128`)),
    DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
    CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i<128 ==> 4*i+4 < 4294967296 /\
                                      4*i+516 < 4294967296 /\ 4*i+1028 < 4294967296`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let rv32_basemul_loop_events k =
  let name = "rv32_basemul_k" ^ string_of_int k ^ "_events" in
  let symbol = try mk_const(name,[]) with Failure _ ->
    mk_var(name,`:int32->int32->int32->int32->num->num->(32 address_uarch_event)list`) in
  new_definition(mk_eq(list_mk_comb(symbol,
    [`d:int32`;`a:int32`;`b:int32`;`c:int32`;`pc:num`;`i:num`]),
    vsubst[`i+1<128`,`again:bool`] (subst[`again:bool`,rv32_basemul_again k]
       (rv32_basemul_pair_events k) |> vsubst(rv32_basemul_bind k `i:num`))));;

let rv32_basemul_inv k events =
  let reads,outputs = rv32_basemul_loop_data k in
  let es = list_mk_comb(fst(strip_comb(lhs(concl(SPEC_ALL events)))),
    [`d:int32`;`a:int32`;`b:int32`;`c:int32`;`pc:num`]) in
  let regs = map (fun (r,v) -> mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],
    vsubst(rv32_basemul_bind k `i:num`) v)) (rv32_basemul_registers k false) in
  list_mk_abs([`i:num`;`s:riscvstate`],list_mk_conj(regs @ [reads;outputs;
     vsubst[es,`evs:num->(32 address_uarch_event)list`] `read events s = APPEND (ENUMERATEL i evs) e`]));;

let RV32_BASEMUL_LOOP_RULE k exec pair events =
  let first,branch,_ = rv32_basemul_loop k in
  let inv = rv32_basemul_inv k events in
  let apply i = rhs(concl(BETA_CONV(mk_comb(inv,i)))) in
  let code = `aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` in
  let ptr base = vsubst [mk_small_numeral base,`v:num`] `word(pc+v):int32` in
  let pre = mk_abs(`s:riscvstate`,list_mk_conj[code;mk_eq(`read PC s`,ptr first);
    snd(dest_abs(apply `0`))]) in
  let _,outs = rv32_basemul_loop_data k in
  let trace = last(conjuncts(snd(dest_abs(apply `128`)))) in
  let post = mk_abs(`s:riscvstate`,list_mk_conj[mk_eq(`read PC s`,ptr(branch+4));vsubst[`128`,`i:num`] outs;trace]) in
  let _,_,_,regs = match snd(strip_comb(snd(dest_imp(snd(strip_forall(concl pair)))))) with
    | [a;b;c;d] -> a,b,c,d | _ -> failwith "RV32_BASEMUL_LOOP_RULE" in
  let rs = lhand regs in
  let stmt = vsubst[pre,`P:riscvstate->bool`;post,`Q:riscvstate->bool`;rs,`R:riscvstate->riscvstate->bool`;
       mk_small_numeral(512*k),`vsize:num`;mk_small_numeral(256*k),`cache:num`]
   `aligned 2 a /\ aligned 2 b /\ aligned 2 c /\ aligned 2 d /\
    ALL (nonoverlapping (d,512)) [a,vsize;b,vsize;c,cache;word pc,libmlkem_size]
    ==> ensures riscv P Q (R ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,512)])` in
  let args = [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`b:int32`;`c:int32`;
              `x:num->int16`;`y:num->int16`;`z:num->int16`;`pc:num`] in
  let shifted = rv32_basemul_bind k `i:num` in
  let argvs = map (vsubst shifted)
    [`a:int32`;`b:int32`;`c:int32`;`d:int32`;`x:num->int16`;`y:num->int16`;`z:num->int16`;
     `pc:num`;if k=3 then `off:int32` else `stop:int32`] in
  let advance = rv32_basemul_progress k in
  let norm = RV32_BASEMUL_NORMALIZE_CONV in
  let norm_tac = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let read value idx =
    FIRST_ASSUM(fun th -> let u,imp = dest_forall(concl th) in
      if rhs(snd(dest_imp imp)) = mk_comb(value,u) then
        MP_TAC(SPEC idx th) THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONV_RULE norm)]
      else NO_TAC) in
  let read_at base stride j low =
    let count = mk_small_numeral(stride*j) in
    let idx = if stride=256 then vsubst[count,`lo:num`;mk_small_numeral low,`h:num`] `lo+2*i+h`
              else vsubst[count,`lo:num`] `lo+i` in read base idx in
  let row j = MAP_EVERY (fun (v,s,h) -> read_at v s j h)
    [`x:num->int16`,256,0;`x:num->int16`,256,1;`z:num->int16`,128,0;
     `y:num->int16`,256,0;`y:num->int16`,256,1] in
  prove(list_mk_forall(args,stmt),
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `128` (rand(ptr first)) (rand(ptr(branch+4))) inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBSUMED_ID_MAYCHANGE_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY row (0--(k-1)) THEN
      MP_TAC(SPECL (`read events s0`::argvs) pair) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN ((RV32_NTT_ALIGNED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
      UNDISCH_THEN `i<128` (fun bound ->
        ASSUME_TAC bound THEN LABEL_TAC "loop_test" (CONV_RULE norm (MP advance bound))) THEN
      REWRITE_TAC[rv32_basemul_slice] THEN norm_tac THEN ASM_REWRITE_TAC[] THEN
      RISCV_BIGSTEP_TAC exec "s1" THEN ENSURES_FINAL_STATE_TAC THEN
      REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;events;APPEND] THEN norm_tac THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "loop_test" (fun th -> PURE_REWRITE_TAC[th;APPEND]) THEN REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[rv32_basemul_ok] THEN DISCH_TAC THEN CONV_TAC norm THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let RV32_BASEMUL_K2_EVENTS = rv32_basemul_loop_events 2;;
let RV32_BASEMUL_K3_EVENTS = rv32_basemul_loop_events 3;;
let RV32_BASEMUL_K4_EVENTS = rv32_basemul_loop_events 4;;

let RV32_BASEMUL_K2_LOOP = assuming_proofs (fun () -> RV32_BASEMUL_LOOP_RULE 2 RV32_BASEMUL_K2_EXEC RV32_BASEMUL_K2_PAIR RV32_BASEMUL_K2_EVENTS);;
let RV32_BASEMUL_K3_LOOP = assuming_proofs (fun () -> RV32_BASEMUL_LOOP_RULE 3 RV32_BASEMUL_K3_EXEC RV32_BASEMUL_K3_PAIR RV32_BASEMUL_K3_EVENTS);;
let RV32_BASEMUL_K4_LOOP = assuming_proofs (fun () -> RV32_BASEMUL_LOOP_RULE 4 RV32_BASEMUL_K4_EXEC RV32_BASEMUL_K4_PAIR RV32_BASEMUL_K4_EVENTS);;
