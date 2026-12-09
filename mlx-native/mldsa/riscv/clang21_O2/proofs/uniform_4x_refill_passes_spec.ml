(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_pass_spec.ml";;

(* A lane with 256 accepted coefficients skips its rejection loop.
   Lane zero restores the next three destinations on both paths.
   Lane three reloads its test and three read pointers from the frame. *)
let mldsa_rv32_uniform_refill_lane lane entry head exit ctr pass =
  let num = mk_small_numeral and s = `s:riscvstate` in
  let src = vsubst[num(864+864*lane),`ofs:num`] `word_add sp (word ofs):int32` in
  let a = `a:int32` in
  let mem k = vsubst[num k,`k:num`] `read(memory :> bytes32(word_add sp (word k))) (s:riscvstate)` in
  let reg r = list_mk_icomb "read" [r;s] in
  let flag = `word(bitval(off<256)):int32` in
  let dsts = [`d1:int32`;`d2:int32`;`d3:int32`] in
  let extra,regs,live =
    match lane with
    | 0 -> (mk_eq(reg `S1`,flag)::mk_eq(reg `S9`,`word_add sp (word 866):int32`)::
           map2 (curry mk_eq) (map mem [40;44;48;52]) (a::dsts)),
           [`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`;`T2`;`T3`],
           list_mk_conj(map2 (curry mk_eq) (map reg [`A6`;`A5`;`A7`]) dsts)
    | 1 -> [mk_eq(reg `S8`,flag);mk_eq(reg `A6`,a)],[`A0`;`A1`;`A2`;`A3`;`A4`],`T`
    | 2 -> [mk_eq(reg `S4`,flag);mk_eq(reg `A5`,a)],[`A0`;`A1`;`A2`;`A3`;`A4`],`T`
    | _ -> [mk_eq(mem 60,flag);mk_eq(reg `A7`,a);mk_eq(mem 56,src);mk_eq(mem 32,`word_add sp (word 3457):int32`);
           mk_eq(mem 36,`word_add sp (word 3458):int32`)],[`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`],`T` in
  let bind = vsubst[num entry,`entry:num`;num exit,`leave:num`;src,`src:int32`;ctr,`ctr:(riscvstate,int32)component`;
    mk_list(`PC`::ctr::regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`;
    mk_abs(s,list_mk_conj extra),`extra:riscvstate->bool`;mk_abs(s,live),`live:riscvstate->bool`] in
  let stmt = bind `aligned 4 (word pc:int32) /\ aligned 4 sp /\ aligned 4 a /\ off<=256 /\
    nonoverlapping (a,1024) (word pc,libmldsa_size) /\ nonoverlapping (a,1024) (sp,4296) ==>
    let b=mldsa_rv32_buffer_byte B in let g=mld_rej_uniform_groups 256 off b 168 in
    ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s = word(pc+entry) /\ read SP s = sp /\ read ctr s = (word off:int32) /\ extra s /\
         read S2 s = word 8380416 /\ read S3 s = word 165 /\ read S5 s = word 256 /\
         read(memory :> bytes(src,168)) s = B /\ read events s = e)
    (\s. read PC s = word(pc+leave) /\ live s /\ read ctr s = (word(mld_rej_uniform_ctr 256 off b 168):int32) /\
         read(memory :> bytes(word_add a (word(4*off)),4*LENGTH(mld_rej_uniform_list b g))) s =
            num_of_wordlist(mld_rej_uniform_list b g) /\
         read events s = APPEND delta e /\ memaccess_inbounds delta [sp,4296] [word_add a (word(4*off)),4*(256-off)])
    (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
     MAYCHANGE [memory :> bytes(word_add a (word(4*off)),4*(256-off))])` in
  let stmt = list_mk_forall([`pc:num`;`sp:int32`;a;`off:num`;`B:num`] @ (if lane=0 then dsts else []),stmt) in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_uniform_refill_lane_" ^ string_of_int lane) (entry,exit) in
  let n = (head-entry)/4 and skip = if lane=3 then 3 else 2 in
  let ar = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let sub = map (fun k->WORD_RULE(vsubst[num k,`k:num`;num(864+k),`ofs:num`]
    `word_sub (word_add sp (word ofs)) (word k):int32 = word_add sp (word 864)`)) [864;1728] in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open optional lane" in
  prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
    ASM_CASES_TAC `off<256` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THENL
      [X_META_EXISTS_TAC `processed:(32 address_uarch_event)list`;X_META_EXISTS_TAC `skipped:(32 address_uarch_event)list`] THEN GEN_TAC THEN BETA_TAC THEN LABEL_TAC "pass" pass THEN
    ENSURES_INIT_TAC "s0" THENL
     [RV32_IMAGE_STEPS_TAC exec (1--n) THEN MLDSA_SIGNING_CALL_TAC ~simps:(sub@ar) exec "pass"
       [`read events s`;`pc:num`;a;src;`off:num`;`B:num`] (n+1) THEN
       W(fun (_,w)->if is_eq w || is_conj w then REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) else ALL_TAC);
      SUBGOAL_THEN `off=256` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--(skip+(if lane=0 then 3 else 0)))] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SIMP_RULE[LE_REFL](SPECL [`256`;`256`] MLD_REJ_UNIFORM_GROUPS_0);
      prove(`!b. mld_rej_uniform_list b 0=[]`,REWRITE_TAC[mld_rej_uniform_list;list_of_seq;FILTER]);
      prove(`!b. mld_rej_uniform_ctr 256 256 b 168=256`,REWRITE_TAC[mld_rej_uniform_ctr;ARITH_RULE `MIN 0 n=0`;SUB_REFL;ADD_CLAUSES]);
      CONJUNCT1 num_of_wordlist;LENGTH;MULT_CLAUSES;ADD_CLAUSES;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    (CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_UNIFORM_4X_REFILL_LANE_0  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_refill_lane 0 0x7680 0x76a4 0x7700 `S10` MLDSA_UNIFORM_4X_REFILL_BUFFER_0);;

let MLDSA_UNIFORM_4X_REFILL_LANE_1  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_refill_lane 1 0x7700 0x7710 0x7754 `S11` MLDSA_UNIFORM_4X_REFILL_BUFFER_1);;

let MLDSA_UNIFORM_4X_REFILL_LANE_2  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_refill_lane 2 0x7754 0x7764 0x77a8 `S6` MLDSA_UNIFORM_4X_REFILL_BUFFER_2);;

let MLDSA_UNIFORM_4X_REFILL_LANE_3  = assuming_proofs (fun () ->
  mldsa_rv32_uniform_refill_lane 3 0x77a8 0x77c4 0x7810 `S7` MLDSA_UNIFORM_4X_REFILL_BUFFER_3);;
