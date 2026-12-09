(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_initial_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_append_spec.ml";;

let rv32_rej_scalar_setup =
 [`read S1 s=r`;`read S2 s=word_add sp (word 2)`;`read S3 s=word_add sp (word 1)`;
  `read S5 s=word 255`;`read S6 s=sp`;`read S7 s=word 3328`;`read S8 s=word 166`];;

let rv32_rej_scalar_filter_rule initial =
  let r=`r:int32` and sp=`sp:int32` and pc=`pc:num` and xs=`xs:(12 word)list` in
  let prev=if initial then `[]:int16 list` else `prev:int16 list` in
  let off=if initial then `0` else `LENGTH(prev:int16 list)` in
  let piece=if initial then `SUB_LIST(0,256)(rv32_rej_sample xs)` else
    vsubst[off,`off:num`] `SUB_LIST(0,256-off)(rv32_rej_sample xs)` in
  let ys=if initial then piece else list_mk_icomb "APPEND" [prev;piece] in
  let len x=mk_comb(`LENGTH:int16 list->num`,x) in
  let ct=len ys and n=if initial then 8 else 1 in
  let need=mk_binop `(<):num->num->bool` ct `256` in
  let loop=SPECL[`e:(32 address_uarch_event)list`;r;off;sp;xs;pc] (el (if initial then 0 else 1) RV32_REJ_LOOPS)
    |> REWRITE_RULE[MULT_CLAUSES;ADD_CLAUSES;SUB_0;WORD_ADD_0;ARITH] |> CONV_RULE RV32_REJ_NORM_CONV in
  let _,_,lpost,_=rv32_rej_components loop in
  let loop_es=lhand(rhs(el 3(conjuncts(snd(dest_abs lpost))))) in
  let jump p t b=list_mk_icomb "EventJump" [mk_pair(rv32_rej_pc p,mk_pair(t,b))] in
  let branch=if initial then 0xb558 else 0xb570 in
  let ebranch=jump branch (mk_cond(need,rv32_rej_pc(branch+4),rv32_rej_pc 0xb5f8)) (mk_neg need) in
  let ev=mk_cons ebranch loop_es in
  let ev=if initial then mk_cond(need,mk_cons(jump 0xb56c (rv32_rej_pc 0xb574) `T`) ev,ev) else ev in
  let public=[r;sp]@(if initial then [] else [prev])@[xs;pc] in
  let name=if initial then "rv32_rej_scalar_initial_events" else "rv32_rej_scalar_refill_events" in
  let ty=itlist mk_fun_ty(map type_of public)(type_of ev) in
  let fn=try mk_mconst(name,ty) with Failure _ -> mk_var(name,ty) in
  let edef=new_definition(mk_eq(list_mk_comb(fn,public),ev)) in
  let bytes=mk_small_numeral(if initial then 504 else 168) and fields=mk_small_numeral(if initial then 336 else 112) in
  let code=`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` in
  let pred cs=mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let data seq=vsubst[seq,`ys:int16 list`] `read(memory :> bytes(r,2*LENGTH(ys:int16 list))) s=num_of_wordlist ys` in
  let pre=pred([code;rv32_rej_reg `PC` (rv32_rej_pc(if initial then 0xb4cc else 0xb588));`read SP s=sp`;`read events s=e`;
          vsubst[bytes,`n:num`] `read(memory :> bytes(sp,n)) s=num_of_wordlist(xs:(12 word)list)`] @
          if initial then [`read S1 s=r`;`read S5 s=sp`] else
          rv32_rej_scalar_setup @ [`read S4 s=word(LENGTH(prev:int16 list))`;data prev]) in
  let es=lhs(concl(SPEC_ALL edef)) in
  let post=pred[rv32_rej_reg `PC` (mk_cond(need,rv32_rej_pc 0xb574,rv32_rej_pc 0xb5f8));
     rv32_rej_reg `S4` (mk_comb(`word:num->int32`,ct));data ys;mk_imp(need,list_mk_conj rv32_rej_scalar_setup);
     vsubst[es,`es:(32 address_uarch_event)list`;bytes,`n:num`]
      `read events s=APPEND es e /\ memaccess_inbounds es [sp:int32,n] [r:int32,512]`] in
  let req=list_mk_conj([`aligned 2 (r:int32)`;mk_eq(mk_comb(`LENGTH:(12 word)list->num`,xs),fields);
      vsubst[bytes,`n:num`] `ALL(nonoverlapping(r:int32,512))[sp,n;word(pc+load1),load1_size]`] @
     (if initial then [] else [`LENGTH(prev:int16 list)<256`])) in
  let frame=`MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3;S4;S5;S6;S7;S8] ,,
             MAYCHANGE [memory :> bytes(r:int32,512)]` in
  let stmt=list_mk_forall(`e:(32 address_uarch_event)list`::public,
        mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame])) in
  if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "Open scalar filter";
  let sim=RV32_REJ_SCALAR_EXEC in
  let path more=
    let steps=if initial then (if more then 7 else 2) else 1 in
    RV32_IMAGE_STEPS_TAC sim ((n+2)--(n+1+steps)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[edef;LENGTH_APPEND;SUB_0;GSYM APPEND_ASSOC;APPEND] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
     DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC;MONOTONE_MAYCHANGE_TAC] in
  prove(stmt,
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN (if initial then ALL_TAC else
       MP_TAC(SPECL[r;off] RV32_REJ_PREFIX_DISJOINT) THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC]) THEN
    SUBGOAL_THEN (mk_binop `(<=):num->num->bool` ct `256`) ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND;LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[ct,`c:num`] `val(word c:int32)=c`) ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[ct,`c:num`] `255<c <=> ~(c<256)`) ASSUME_TAC THENL [ARITH_TAC;ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;SUB_0]) THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC sim (1--n) THEN
    MP_TAC(INST[mk_comb(`read events`,mk_var("s"^string_of_int n,`:riscvstate`)),`e:(32 address_uarch_event)list`] loop) THEN
    ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN
    RISCV_BIGSTEP_TAC sim ("s"^string_of_int(n+1)) THEN
    (if initial then ALL_TAC else MP_TAC(SPECL[r;prev;piece;mk_var("s"^string_of_int(n+1),`:riscvstate`)] RV32_READ_BYTES16_APPEND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    ASM_CASES_TAC(rhs(concl(REWRITE_CONV[LENGTH_APPEND;SUB_0] need))) THENL [path true;path false]);;

let RV32_REJ_SCALAR_INITIAL_FILTER = assuming_proofs (fun () -> rv32_rej_scalar_filter_rule true);;
let RV32_REJ_SCALAR_REFILL_FILTER = assuming_proofs (fun () -> rv32_rej_scalar_filter_rule false);;
