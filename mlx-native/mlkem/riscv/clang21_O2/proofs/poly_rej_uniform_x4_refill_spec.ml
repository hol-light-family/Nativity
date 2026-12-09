(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_initial_spec.ml";;

let rv32_rej_refill_offsets = [0xb1b8;0xb26c;0xb2e0;0xb354;0xb3cc];;

let rv32_rej_refill_rule lane =
  let start = el lane rv32_rej_refill_offsets and stop = el (lane+1) rv32_rej_refill_offsets in
  let stack n = rv32_rej_at `sp:int32` n in
  let dst = el lane [`S4`;`A5`;`S2`;`S1`] and ctr = el lane rv32_rej_count_regs in
  let flag = `if n<256 then word 1:int32 else word 0` in
  let slot n v = vsubst[stack n,`p:int32`;v,`v:int32`] `read(memory :> bytes32 p) s = v` in
  let reg = rv32_rej_reg in
  let setup = match lane with
    | 0 -> [reg `S4` flag;reg `S1` (stack 833);reg `S2` `out3:int32`;reg `S3` `out2:int32`;
            slot 12 `r:int32`;slot 16 `out1:int32`;slot 24 `flag1:int32`;slot 28 `flag2:int32`]
    | 1 -> [reg dst `r:int32`;reg `T1` flag]
    | 2 -> [reg dst `r:int32`;reg `A7` flag]
    | _ -> [reg dst `r:int32`;slot 20 flag] in
  let restored = if lane=0 then [reg `T0` (stack 833);reg `S1` `out3:int32`;reg `S2` `out2:int32`;
                                reg `A5` `out1:int32`;reg `T1` `flag1:int32`;reg `A7` `flag2:int32`] else [] in
  let ap = stack(832+512*lane) and stack_reads = if lane=0 then [12;16;24;28] else if lane=3 then [20] else [] in
  let rr = mk_list(mk_pair(ap,`168`)::map (fun o' -> mk_pair(stack o',`4`)) stack_reads,`:int32#num`) in
  let code = `aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` in
  let state cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let pre = state ([code;reg `PC` (rv32_rej_pc start);`read SP s=sp`;reg ctr `word n:int32`;
                    reg `S9` `word 3328:int32`;reg `S8` `word 255:int32`;reg `S7` `word 166:int32`;
                    `read events s=e`;vsubst[ap,`p:int32`]
                    `read(memory :> bytes(p,168)) s = num_of_wordlist(xs:(12 word)list)`] @ setup) in
  let loop = SPECL[`e:(32 address_uarch_event)list`;`r:int32`;`n:num`;stack 832;`xs:(12 word)list`;`pc:num`]
    (el (6+lane) RV32_REJ_LOOPS) |> CONV_RULE RV32_REJ_NORM_CONV in
  let _,_,post,frame = rv32_rej_components loop in
  let outputs = conjuncts(snd(dest_abs post)) in
  let inner = lhand(rhs(el 3 outputs)) in
  let off = if lane=3 then 8 else 4 in
  let skip = if lane=0 then 0xb254 else stop in
  let jump = vsubst[rv32_rej_pc(start+off),`p:int32`;rv32_rej_pc skip,`t:int32`;
                    rv32_rej_pc(start+off+4),`u:int32`]
    `EventJump(p:int32,(if n<256 then u else t),~(n<256))` in
  let load o' = vsubst[stack o',`a:int32`] `EventLoad(a:int32,4)` in
  let initial = jump::(if lane=3 then [load 20] else []) in
  let entered = mk_list((if lane=0 then map load [24;28;12;16] else []) @ initial,`:32 address_uarch_event`) in
  let skipped = mk_list((if lane=0 then map load [24;28;16] else []) @ initial,`:32 address_uarch_event`) in
  let expr = mk_cond(`n<256`,list_mk_icomb "APPEND" [inner;entered],skipped) in
  let args = [`r:int32`;`n:num`;`sp:int32`;`xs:(12 word)list`;`pc:num`] in
  let name = Printf.sprintf "rv32_rej_refill_%x_events" start in
  let typ = itlist(fun v t -> mk_fun_ty(type_of v)t) args (type_of expr) in
  let fn = try mk_const(name,[]) with Failure _ -> mk_var(name,typ) in
  let def = new_definition(mk_eq(list_mk_comb(fn,args),expr)) in
  let event = lhs(concl(SPEC_ALL def)) in
  let actual = state([reg `PC` (rv32_rej_pc stop);el 1 outputs;el 2 outputs;
    vsubst[event,`es:(32 address_uarch_event)list`;rr,`rr:(int32#num)list`]
       `read events s = APPEND es e /\ memaccess_inbounds es rr [r,512]`] @ restored) in
  let regs = dest_list(rand(lhand frame)) in
  let extra = if lane=0 then [`A0`;`A4`;`A5`;`A6`;`A7`;`T0`;`T1`;`S1`;`S2`;`S4`] else [`A0`] in
  let frame = subst[list_mk_icomb "MAYCHANGE" [mk_list(union regs extra,type_of `PC`)],lhand frame] frame in
  let req = vsubst[rr,`rr:(int32#num)list`]
   `n<=256 /\ LENGTH(xs:(12 word)list)=112 /\ aligned 2 r /\ aligned 4 (sp:int32) /\
    ALL (nonoverlapping (r,512)) (CONS (word(pc+load1):int32,load1_size) rr)` in
  let args = `e:(32 address_uarch_event)list`::args @
    (if lane=0 then [`out1:int32`;`out2:int32`;`out3:int32`;`flag1:int32`;`flag2:int32`] else []) in
  let full = list_mk_forall(args,mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;actual;frame])) in
  let exec = RV32_REJ_X4_EXEC in
  let branch = off/4+1 in
  let rest = if lane=0 then 10 else 2 in
  let path todo =
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--branch) THEN
    (if todo then
       RV32_IMAGE_STEPS_TAC exec ((branch+1)--(branch+rest)) THEN
       FIRST_ASSUM(fun th ->
          if lhs(concl th) <> mk_comb(`read events`,mk_var("s"^string_of_int(branch+rest),`:riscvstate`))
          then failwith "events" else MP_TAC(INST[rhs(concl th),`e:(32 address_uarch_event)list`] loop)) THEN
       REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[ARITH] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
       ASM_REWRITE_TAC[ARITH] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(branch+rest+1))
     else if lane=0 then RV32_IMAGE_STEPS_TAC exec ((branch+1)--(branch+6)) else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[def;GSYM APPEND_ASSOC;APPEND;SUB_REFL;
       SUB_LIST_CLAUSES;LENGTH;ADD_CLAUSES;MULT_CLAUSES;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;num_of_wordlist] THEN
    FIRST [DISCHARGE_MEMACCESS_INBOUNDS_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC] in
  prove(full,REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ASM_CASES_TAC `n<256` THENL
     [path true;SUBGOAL_THEN `n=256` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;path false]]),def;;

let RV32_REJ_X4_REFILL_LANES = assuming_proofs (fun () -> map rv32_rej_refill_rule (0--3));;
