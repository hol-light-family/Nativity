(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/compress_unrolled_layout.ml";;
needs "mlkem/riscv/lib/compress_group.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/full.ml";;
needs "mlkem/riscv/lib/poly_loop.ml";;
needs "lib/layout.ml";;

let rv32_compress_cursor bits =
  if bits=1 then
    `read A0 s = word_add r (word i) /\ read A1 s = word_add a (word(16*i+8)) /\
     read A2 s = word_add r (word 32) /\ read A3 s = word recip /\ read A4 s = word bias`
  else if bits<=5 then
    `read A0 s = word_add r (word(stride*i+r_bias)) /\ read A2 s = word_add a (word(advance*i+lanes)) /\
     read A1 s = word_add a (word(512+lanes)) /\ read A3 s = word recip /\ read A4 s = word bias`
  else
    `read A0 s = word_add r (word(stride*i+r_bias)) /\ read A3 s = word_add a (word(advance*i+lanes)) /\
     read A1 s = word_add a (word(512+lanes)) /\ read A2 s = word 1 /\ read A4 s = word recip`;;

let rv32_compress_iteration bits =
  let at = rv32_compress_terms bits and _,lanes,stride,_,_,_ = rv32_compress_layout bits in
  let load k = vsubst [mk_small_numeral(2*k),`off:num`]
    `EventLoad(word_add a (word(advance*i+off)):int32,2)`
  and store k = vsubst [mk_small_numeral k,`off:num`]
    `EventStore(word_add r (word(stride*i+off)):int32,1)` in
  let events = if bits=1 then store 0::flat(map (fun j -> [load j;store 0]) (0--7))
    else map load (0--(lanes-1)) @ map store (if stride=5 then [4;0;1;2;3] else 0--(stride-1)) in
  let jump = `EventJump(word(pc+branch),word(if i+1<groups then pc+head else pc+after):int32,(i+1<groups))` in
  let body = at(list_mk_abs([`a:int32`;`r:int32`;`pc:num`;`i:num`],mk_list(jump::rev events,type_of jump))) in
  new_definition(mk_eq(mk_var("rv32_compress_d" ^ string_of_int bits ^ "_events",type_of body),body));;

let rv32_compress_invariant bits ev group =
  let at = rv32_compress_terms bits and j = `j:num` in
  let value = mk_abs(j,mk_icomb(`val:N word->num`,list_mk_comb(lhs(concl group),[`x:num->int16`;j]))) in
  let prefix = vsubst [value,`g:num->num`]
    `read(memory :> bytes(r,stride*i)) s = rv32_compress_prefix stride g i` in
  let trace = vsubst [lhs(concl ev),`f:int32->int32->num->num->(32 address_uarch_event)list`]
    `read events s = APPEND (ENUMERATEL i (f (a:int32) (r:int32) (pc:num))) e` in
  at(list_mk_abs([`i:num`;`s:riscvstate`],list_mk_conj
    [rv32_compress_cursor bits;`!j. j<256 ==> read(memory :> bytes16(word_add a (word(2*j)))) s = x j`;prefix;trace]));;

let rv32_compress_image_loop_stmt segment bits ev group =
  let at = rv32_compress_terms bits and inv = rv32_compress_invariant bits ev group in
  let instance i = rhs(concl((TOP_DEPTH_CONV BETA_CONV THENC
    REWRITE_CONV[MULT_CLAUSES; ADD_CLAUSES; rv32_compress_prefix; READ_MEMORY_BYTES_TRIVIAL;
                 ENUMERATEL; APPEND; WORD_ADD_0] THENC NUM_REDUCE_CONV)
     (list_mk_comb(inv,[i;`s:riscvstate`])))) in
  let pre = mk_abs(`s:riscvstate`,list_mk_conj
    [vsubst[segment,`segment:byte list`] `aligned_bytes_loaded s (word(pc+load1)) segment`;
     `read PC s = word(pc+head)`;instance `0`]) in
  let post = mk_abs(`s:riscvstate`,list_mk_conj
    (`read PC s = word(pc+after)`::rev(fst(chop_list 2 (rev(conjuncts(instance(at `groups:num`))))))) ) in
  let regs = if bits=11 then `MAYCHANGE [PC;A0;A3;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6;S0;S1;S2;S3;S4;S5;S6]`
    else `MAYCHANGE [PC;A0;A1;A2;A3;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6]` in
  let body = at(vsubst [pre,`pre:riscvstate->bool`;post,`post:riscvstate->bool`;regs,`regs:riscvstate->riscvstate->bool`]
    `aligned 2 a /\ ALL (nonoverlapping (r,packed)) [a,512;word(pc+load1),load1_size]
     ==> ensures riscv pre post (regs ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r,packed)])`) in
  list_mk_forall([`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;`x:num->int16`;`pc:num`],body);;

let RV32_COMPRESS_LOOP_TAC bits ev group exec =
  let at = rv32_compress_terms bits and _,lanes,stride,head,branch,_ = rv32_compress_layout bits in
  let steps = (branch-head)/4+1 in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC (at `groups:num`) (at `pc+head:num`) (at `pc+after:num`)
    (rv32_compress_invariant bits ev group) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; ENUMERATEL; APPEND; WORD_ADD_0; READ_MEMORY_BYTES_TRIVIAL;
                 rv32_compress_prefix] THEN TRY(CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THEN ASM_SIMP_TAC[] THEN TRY SUBSUMED_ID_MAYCHANGE_TAC] THEN
  SUBGOAL_THEN (at `aligned 2 (word_add a (word(advance*i+lanes)):int32)`) ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
  MAP_EVERY (fun j ->
    let idx = if j=0 then at `lanes*i:num` else
      at(vsubst [mk_small_numeral j,`offset:num`] `lanes*i+offset:num`) in
    FIRST_ASSUM(MP_TAC o SPEC idx o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(ASSUME_TAC o CONV_RULE POLYVEC_INDEX_CONV)]) (0--(lanes-1)) THEN
  RV32_IMAGE_STEPS_TAC exec (1--steps) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES] (if bits=1 then RV32_STRIDE_BRANCH_RULE 32 1 0
                else RV32_STRIDE_BRANCH_RULE (256/lanes) (2*lanes) lanes)];;

let RV32_COMPRESS_PACK_TAC bits group =
  let at = rv32_compress_terms bits and _,lanes,_,_,_,_ = rv32_compress_layout bits in
  let normalize = REWRITE_CONV[riscv_mulhu; WORD_RULE `word_mul y (word 1):int32 = y`] THENC DEPTH_CONV WORD_RED_CONV in
  let raw j =
    let idx = at(if j=0 then `lanes*i:num` else
      vsubst [mk_small_numeral j,`n:num`] `lanes*i+n:num`) in
    rhs(concl(normalize(rv32_compress_raw bits (mk_comb(`x:num->int16`,idx))))) in
  let words = map raw (0--(lanes-1)) in
  let packing ((_,w) as gl) =
    let vars = map (fun _ -> genvar `:int32`) words in
    let th = BITBLAST_RULE(subst (zip vars words) w) in ACCEPT_TAC(INST (zip words vars) th) gl in
  REWRITE_TAC[ARITH_RULE(at `stride*(i+1)=stride*i+stride`);RV32_PACKED_GROUP_EXTEND;
              REWRITE_RULE[ADD1](CONJUNCT2 rv32_compress_prefix)] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL; MULT_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RV32_READ_PACKED_GROUP THEN CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV); CONV_TAC EXPAND_CASES_CONV] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[group; riscv_mulhu; WORD_RULE `word_mul y (word 1):int32 = y`] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REPEAT CONJ_TAC THEN packing;;

let RV32_COMPRESS_FINISH_TAC bits ev group =
  CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN CONJ_TAC THENL
   [RV32_COMPRESS_PACK_TAC bits group;
    REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC(ONCE_DEPTH_CONV RV32_OFFSET_CONV) THEN
    REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; ev; APPEND; MULT_CLAUSES; ADD_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]];;

let RV32_COMPRESS_BOUNDS bits ev =
  let at = rv32_compress_terms bits in
  prove (at(vsubst [lhs(concl ev),`f:int32->int32->num->num->(32 address_uarch_event)list`]
    `!(a:int32) (r:int32) (pc:num). memaccess_inbounds (ENUMERATEL groups (f a r pc)) [a,512;r,packed] [r,packed]`),
    REPEAT GEN_TAC THEN MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ev] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let RV32_COMPRESS_IMAGE_FULL_TAC segment loaded bits exec ev loop prefix =
  let at = rv32_compress_terms bits and name,_,_,head,branch,_ = rv32_compress_layout bits in
  let entry = layout name and spills = bits=11 in
  let first = (head-entry)/4 in
  let state = mk_var("s" ^ string_of_int first,`:riscvstate`) in
  let trace_tail = `body:(32 address_uarch_event)list` in
  let parts = if spills then
    let offsets = map (fun j -> mk_small_numeral(4*j)) (1--7) in
    let mem_events op = map (fun n -> vsubst [n,`off:num`] op) offsets in
    let loads = mem_events `EventLoad(word_add sp (word off):int32,4)`
    and stores = mem_events `EventStore(word_add sp (word off):int32,4)` in
    itlist (fun ev tl -> list_mk_icomb "CONS" [ev;tl]) (`EventJump(word(pc+ret),ra:int32,T)`::loads)
      (list_mk_icomb "APPEND" [trace_tail;mk_list(stores,type_of(hd stores))]) else
    `CONS (EventJump(word(pc+ret),ra:int32,T)) body` in
  let body = list_mk_comb(`ENUMERATEL:num->(num->(32 address_uarch_event)list)->(32 address_uarch_event)list`,
    [at `groups:num`;list_mk_comb(lhs(concl ev),[`a:int32`;`r:int32`;`pc:num`])]) in
  let trace = list_mk_abs([`a:int32`;`r:int32`;`pc:num`] @ (if spills then [`sp:int32`] else []) @ [`ra:int32`],
    vsubst [mk_small_numeral(branch+(if spills then 36 else 4)),`ret:num`;body,`body:(32 address_uarch_event)list`] parts) in
  EXISTS_TAC trace THEN MAP_EVERY X_GEN_TAC
   [`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;`x:num->int16`;`pc:num`;
    `addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] THEN
  (if spills then WORD_FORALL_OFFSET_TAC 32 THEN X_GEN_TAC `sp:int32` else ALL_TAC) THEN X_GEN_TAC `ra:int32` THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (if spills then ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("init_" ^ name_of r) r) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] else ALL_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst[segment,`segment:byte list`] `aligned_bytes_loaded s0 (word(pc+load1)) segment`) ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
                         loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--first) THEN
  MP_TAC(SPECL [vsubst [state,`s:riscvstate`] `read events s`;`r:int32`;`a:int32`;`x:num->int16`;`pc:num`] loop) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(first+1)) THEN
  RV32_IMAGE_STEPS_TAC exec ((first+2)--(first+(if spills then 10 else 2))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [DISCH_TAC THEN ASM_SIMP_TAC[prefix; LE_REFL] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1(conjuncts body)))) THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
  ASSUME_TAC(SPECL [`a:int32`;`r:int32`;`pc:num`] (RV32_COMPRESS_BOUNDS bits ev)) THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_COMPRESS_IMAGE_FULL_RULE bits segment loaded exec stmt =
  let group=rv32_compress_group bits and events=rv32_compress_iteration bits in
  let prefix=RV32_COMPRESS_PREFIX_RULE bits group (RV32_COMPRESS_FIELD_RULE bits) in
  let loop=prove(rv32_compress_image_loop_stmt segment bits events group,
    RV32_COMPRESS_LOOP_TAC bits events group exec THEN RV32_COMPRESS_FINISH_TAC bits events group) in
  prove(stmt,RV32_COMPRESS_IMAGE_FULL_TAC segment loaded bits exec events loop prefix);;
