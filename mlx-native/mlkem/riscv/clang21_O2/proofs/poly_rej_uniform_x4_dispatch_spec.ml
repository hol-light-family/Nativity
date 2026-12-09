(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_initial_spec.ml";;

let rv32_rej_dispatch_rule initial =
  let all f = map f (0--3) in
  let c j = rv32_rej_lane j `c:num->num` in
  let need j = mk_binop `(<):num->num->bool` (c j) `256` in
  let flag j = mk_cond(need j,`word 1:int32`,`word 0:int32`) in
  let more = list_mk_disj(all need) in
  let offset = rv32_rej_at `sp:int32` in
  let slot n v = vsubst[offset n,`p:int32`;v,`v:int32`] `read(memory :> bytes32 p) s = v` in
  let store n = vsubst[offset n,`p:int32`] `EventStore(p:int32,4)` in
  let target p = if initial && p<3 then 0xb160 else if initial then 0xb3f0 else 0xb178 in
  let site j = el j (if initial then [0xb148;0xb14c;0xb154;0xb15c] else [0xb3e0;0xb3e4;0xb3e8;0xb3ec]) in
  let jump j =
    let b = if initial && j=3 then mk_neg(need j) else need j in
    vsubst[rv32_rej_pc(site j),`p:int32`;rv32_rej_pc(target j),`t:int32`;rv32_rej_pc(site j+4),`n:int32`;
           b,`b:bool`] `EventJump(p:int32,(if b then t else n),b)` in
  let rec events j prior =
    let now = mk_cons (jump j) prior in
    if j=3 then now else mk_cond(need j,now,events (j+1) now) in
  let tr = events 0 (mk_list((if initial then [store 16] else []),`:32 address_uarch_event`)) in
  let tr = if initial then mk_cond(more,mk_cons (store 12) tr,tr) else tr in
  let name = if initial then "rv32_rej_initial_dispatch" else "rv32_rej_refill_dispatch" in
  let args = [`c:num->num`;`pc:num`] @ (if initial then [`sp:int32`] else []) in
  let ty = itlist mk_fun_ty (map type_of args) (type_of tr) in
  let fn = try mk_mconst(name,ty) with Failure _ -> mk_var(name,ty) in
  let events = new_definition(mk_eq(list_mk_comb(fn,args),tr)) in
  let req = list_mk_conj(all(fun j -> vsubst[c j,`n:num`] `n<=256`) @ if initial then
    [`aligned 4 (sp:int32) /\ nonoverlapping (word_add sp (word 12),8) (word(pc+load1),load1_size)`] else []) in
  let pred cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let reg = rv32_rej_reg in
  let pre = pred([`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;
    reg `PC` (rv32_rej_pc(if initial then 0xb140 else 0xb3cc));`read events s=e`] @
    all(fun j -> reg (el j rv32_rej_count_regs) (mk_comb(`word:num->int32`,c j))) @
    (if initial then [`read SP s=sp`;`read S3 s=out1`;`read S4 s=out0`] else [])) in
  let regs = if initial then [`PC`;`A0`;`A1`;`S7`;`S8`;`S9`] else [`PC`;`A0`;`A1`;`T1`;`T3`;`T2`] in
  let frame = vsubst[mk_list(regs,type_of `PC`),`rs:((riscvstate,int32)component)list`]
     `MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE [events]` in
  let frame = if initial then vsubst[frame,`fr:riscvstate->riscvstate->bool`]
       `(fr:riscvstate->riscvstate->bool) ,, MAYCHANGE [memory :> bytes(word_add sp (word 12):int32,8)]` else frame in
  let cont = if initial then [reg `A1` (flag 3);reg `S7` `word 166:int32`;reg `S8` `word 255:int32`;
             reg `S9` `word 3328:int32`;slot 12 `out0:int32`;slot 16 `out1:int32`]
             else all(fun j -> reg (el j rv32_rej_flag_regs) (flag j)) in
  let es = lhs(concl(SPEC_ALL events)) in
  let ws = if initial then `[word_add sp (word 12):int32,8]` else `[]:(int32#num)list` in
  let post = pred[reg `PC` (mk_cond(more,rv32_rej_pc 0xb178,rv32_rej_pc 0xb3f0));mk_imp(more,list_mk_conj cont);
      vsubst[es,`es:(32 address_uarch_event)list`;ws,`ws:(int32#num)list`]
        `read events s = APPEND es e /\ memaccess_inbounds es [] ws`] in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`] @ args @
         (if initial then [`out0:int32`;`out1:int32`] else []),mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame])) in
  let path first =
    let n = if initial then el first [9;10;12;14;8] else min 9 (6+first) in
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC RV32_REJ_X4_EXEC (1--n) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[events;APPEND;bitval] THEN
    TRY(DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REPEAT CONJ_TAC THEN FIRST [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC;ASM_ARITH_TAC] in
  let rec cases j = if j=4 then path j else ASM_CASES_TAC(need j) THENL [path j;cases(j+1)] in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY(fun j ->
    SUBGOAL_THEN (vsubst[c j,`n:num`] `val(word n:int32)=n`) ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN ASM_ARITH_TAC;ALL_TAC]) (0--3) THEN
    SUBGOAL_THEN `255<(c:num->num) 3 <=> ~(c 3<256)` ASSUME_TAC THENL [ARITH_TAC;ALL_TAC] THEN cases 0);;

let RV32_REJ_X4_INITIAL_DISPATCH = assuming_proofs (fun () -> rv32_rej_dispatch_rule true);;
let RV32_REJ_X4_REFILL_DISPATCH = assuming_proofs (fun () -> rv32_rej_dispatch_rule false);;
