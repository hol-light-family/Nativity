(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_refill_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_stream_spec.ml";;

let RV32_REJ_PREFIX_DISJOINT_STMT =
 `!r:int32. !n. n<=256 ==> nonoverlapping (r,2*n)
       (word_add r (word(2*n)),2*(256-n))`;;

let RV32_REJ_PREFIX_DISJOINT = assume_spec RV32_REJ_PREFIX_DISJOINT_STMT;;

let RV32_REJ_X4_REFILL_PROOF () =
  let all f = map f (0--3) and sp = `sp:int32` and pc = `pc:num` in
  let slots = rv32_rej_slots sp and stack = rv32_rej_at sp in
  let prev j = rv32_rej_lane j `prev:num->int16 list` in
  let len ys = mk_comb(`LENGTH:int16 list->num`,ys) in
  let n j = len(prev j) in
  let flag j = vsubst[n j,`c:num`] `if c<256 then word 1:int32 else word 0` in
  let piece j = vsubst[n j,`c:num`;rv32_rej_fields j,`xs:(12 word)list`]
              `SUB_LIST(0,256-c)(rv32_rej_sample xs)` in
  let updated j = list_mk_icomb "APPEND" [prev j;piece j] in
  let reg = rv32_rej_reg and word v = mk_comb(`word:num->int32`,v) in
  let args j = [rv32_rej_out j;n j;sp;rv32_rej_fields j;pc] in
  let loops = all(fun j ->
    SPECL(`e:(32 address_uarch_event)list`::args j @
          (if j=0 then [rv32_rej_out 1;rv32_rej_out 2;rv32_rej_out 3;flag 1;flag 2] else []))
       (fst(el j RV32_REJ_X4_REFILL_LANES))) in
  let ev j = list_mk_comb(fst(strip_comb(lhs(concl(SPEC_ALL(snd(el j RV32_REJ_X4_REFILL_LANES)))))),args j) in
  let es = end_itlist (fun a b -> list_mk_icomb "APPEND" [a;b]) (rev(all ev)) in
  let public = all rv32_rej_out @ [sp;`prev:num->int16 list`;`fields:num->(12 word)list`;pc] in
  let name = "rv32_rej_x4_refill_events" in
  let ty = itlist mk_fun_ty (map type_of public) (type_of es) in
  let fn = try mk_mconst(name,ty) with Failure _ -> mk_var(name,ty) in
  let events = new_definition(mk_eq(list_mk_comb(fn,public),es)) in
  let es = lhs(concl(SPEC_ALL events)) in
  let ys j seq = vsubst[rv32_rej_out j,`a:int32`;seq,`ys:int16 list`]
    `read(memory :> bytes(a,2*LENGTH(ys:int16 list))) s = num_of_wordlist ys` in
  let slot off v = vsubst[stack off,`p:int32`;v,`v:int32`] `read(memory :> bytes32 p) s = v` in
  let state l = mk_abs(`s:riscvstate`,list_mk_conj l) in
  let pre = state
   ([`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;
     reg `PC` (rv32_rej_pc 0xb1b8);`read SP s=sp`;`read events s=e`;
     reg `S7` (word `166`); reg `S8` (word `255`);reg `S9` (word `3328`);
     reg `S1` (stack 833);reg `S2` (rv32_rej_out 3);reg `S3` (rv32_rej_out 2);reg `S4` (flag 0);
     slot 12 (rv32_rej_out 0);slot 16 (rv32_rej_out 1);slot 20 (flag 3);slot 24 (flag 1);slot 28 (flag 2)] @
    all(fun j -> reg (el j rv32_rej_count_regs) (word(n j))) @ all(fun j -> ys j (prev j)) @
    all(fun j -> vsubst[el j slots,`p:int32`;rv32_rej_fields j,`xs:(12 word)list`]
      `read(memory :> bytes(p,168)) s = num_of_wordlist(xs:(12 word)list)`)) in
  let outputs = mk_list(all(fun j->mk_pair(rv32_rej_out j,`512`)),`:int32#num`) in
  let at = vsubst[outputs,`outputs:(int32#num)list`] in
  let post = state([reg `PC` (rv32_rej_pc 0xb3cc);reg `S1` (rv32_rej_out 3);reg `S2` (rv32_rej_out 2);reg `T0` (stack 833)] @
    all(fun j -> reg (el j rv32_rej_count_regs) (word(len(updated j)))) @ all(fun j -> ys j (updated j)) @
    [at(vsubst[es,`es:(32 address_uarch_event)list`]
       `read events s=APPEND es e /\ memaccess_inbounds es [sp:int32,2880] (outputs:(int32#num)list)`)]) in
  let req = list_mk_conj
    (at `aligned 4 (sp:int32) /\ PAIRWISE nonoverlapping outputs /\
         ALLPAIRS nonoverlapping outputs [sp,2880;word(pc+load1),load1_size]` ::
       all(fun j -> list_mk_conj[mk_comb(`aligned 2:int32->bool`,rv32_rej_out j);
         mk_binop `(<=):num->num->bool` (n j) `256`;
         mk_eq(mk_comb(`LENGTH:(12 word)list->num`,rv32_rej_fields j),`112`)])) in
  let regs = itlist union (map (fun th -> let _,_,_,f = rv32_rej_components th in
                                          dest_list(rand(lhand f))) loops) [] in
  let writes = mk_list(all(fun j -> vsubst[rv32_rej_out j,`r:int32`] `memory :> bytes(r:int32,512)`),
                       type_of `memory :> bytes(r:int32,512)`) in
  let frame = vsubst[mk_list(regs,type_of `PC`),`rs:((riscvstate,int32)component)list`;
                     writes,`ws:((riscvstate,num)component)list`]
     `MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
      MAYCHANGE (ws:((riscvstate,num)component)list)` in
  let binders = `e:(32 address_uarch_event)list`::all rv32_rej_out@[sp;`prev:num->int16 list`;`fields:num->(12 word)list`;pc] in
  let full = list_mk_forall(binders,mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame])) in
  let apply j =
    let state = mk_var("s"^string_of_int j,`:riscvstate`) and next = mk_var("s"^string_of_int(j+1),`:riscvstate`) in
    FIRST_ASSUM(fun th -> if lhs(concl th) <> mk_comb(`read events`,state) then failwith "events" else
      MP_TAC(INST[rhs(concl th),`e:(32 address_uarch_event)list`] (el j loops))) THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    RISCV_BIGSTEP_TAC RV32_REJ_X4_EXEC ("s"^string_of_int(j+1)) THEN
    MP_TAC(SPECL[rv32_rej_out j;prev j;piece j;next] RV32_READ_BYTES16_APPEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_binop `(<=):num->num->bool` (len(updated j)) `256`) ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND;LENGTH_SUB_LIST;SUB_0] THEN ASM_ARITH_TAC;ALL_TAC] in
  prove(full,REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MAP_EVERY (fun j -> MP_TAC(SPECL[rv32_rej_out j;n j] RV32_REJ_PREFIX_DISJOINT) THEN
                        ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--3) THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY apply (0--3) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[events;GSYM APPEND_ASSOC] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let RV32_REJ_X4_REFILL = assuming_proofs RV32_REJ_X4_REFILL_PROOF;;
