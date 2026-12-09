(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_once_x4_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

(* From the return of x4_init to the first rejection loop. The uniform
   sampler starts with five SHAKE128 blocks; eta=2 starts with one
   SHAKE256 block, eta=4 with two. Its four 66-byte messages are already
   in the frame at this point. The uniform sampler receives four 34-byte
   messages 64 bytes apart in its caller's buffer. *)
let mldsa_rv32_sampler_initial matrix first absorb_call sqcall count =
  let num = mk_small_numeral in
  let rate,len,coff,source0,sstride,out0,ostride,absorb_entry,squeeze_entry,absorb,squeeze =
    if matrix then 168,34,64,0,64,864,864,layout "mldsa_shake128x4_absorb_once",
      layout "mldsa_shake128x4_squeezeblocks",
      MLDSA_SHAKE128X4_ABSORB_ONCE_SHORT_IMAGE_FULL,MLDSA_NATIVE_SHAKE128X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    else 136,66,32,832,96,1216,(if count=1 then 160 else 288),
      layout "mldsa_shake256x4_absorb_once",layout "mldsa_shake256x4_squeezeblocks",
      MLDSA_SHAKE256X4_ABSORB_ONCE_SHORT_IMAGE_FULL,MLDSA_NATIVE_SHAKE256X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let sp = `sp:int32` and s = `s:riscvstate` in
  let seed = if matrix then `seed:int32` else sp in
  let addr p k = if k=0 then p else list_mk_icomb "word_add" [p;mk_icomb(`word:num->int32`,num k)] in
  let source i=addr seed (source0+sstride*i) and dest i=addr sp (out0+ostride*i) in
  let source_at p off stride = vsubst[p,`p:int32`;num off,`off:num`;num stride,`stride:num`]
    `\j. word_add p (word(off+stride*j)):int32` in
  let inputs = source_at seed source0 sstride and outputs = source_at sp out0 ostride in
  let ctx = addr sp coff and size = rate*count and depth = 336+out0+3*ostride+rate*count in
  let scratch = `word_sub sp (word 336):int32` in
  let regions = [(scratch,336);(ctx,800)] @ map (fun i->dest i,size) (0--3) @
                (if matrix then [addr sp 56,4] else []) in
  let components = mk_list(map(fun (p,n)->vsubst[p,`p:int32`;num n,`n:num`] `memory :> bytes(p,n)`) regions,
    `:((riscvstate,num)component)`) in
  let writes = mk_list(map(fun(p,n)->mk_pair(p,num n)) regions,`:int32#num`) in
  let reads = mk_list(map(fun(p,n)->mk_pair(p,num n)) (regions @ map(fun i->source i,len)(0--3)) @
                      [`word(pc + got_memset):int32,4`;`word(pc + rodata_mld_KeccakF_RoundConstants):int32,192`;`ea:int32,el:num`],`:int32#num`) in
  let reads_regs = if matrix then [`read S6 s = seed:int32`;mk_eq(`read S2 s:int32`,dest 3)]
    else map2(fun r p->mk_eq(list_mk_icomb "read"[r;s],p)) [`S9`;`S10`;`S11`] (map source [1;2;3]) in
  let post_regs = if matrix then vsubst[dest 3,`p:int32`] `read(memory :> bytes32(word_add sp (word 56))) s = p`
    else mk_eq(`read S1 s:int32`,dest 0) in
  let active = vsubst[num rate,`r:num`;num len,`len:num`] `\j. mld_keccak_absorb_once r 31 len ((M:num->num) j)` in
  let bind = vsubst[num first,`first:num`;num(sqcall+4),`stop:num`;num len,`len:num`;num size,`size:num`;
     num rate,`r:num`;num count,`n:num`;num depth,`depth:num`;active,`state:num->1600 word`;ctx,`ctx:int32`;
     inputs,`inputs:num->int32`;outputs,`outputs:num->int32`;components,`ws:((riscvstate,num)component)list`;
     reads,`rr:(int32#num)list`;writes,`wr:(int32#num)list`;mk_abs(s,list_mk_conj reads_regs),`live:riscvstate->bool`;
     mk_abs(s,post_regs),`live_out:riscvstate->bool`;
     (if matrix then `nonoverlapping (seed:int32,226) (word_sub sp (word 336),depth)` else `T`),`extra:bool`;
     (if matrix then `MAYCHANGE_REGS_PERMITTED_BY_ABI` else `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1]`),
      `regs:riscvstate->riscvstate->bool`] in
  let stmt = bind
   `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 (mf:int32) /\ extra /\
     ALL (nonoverlapping (word_sub sp (word 336),depth)) [word pc,libmldsa_size;ea,el] ==>
     ?delta. ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
           read PC s = word(pc+first) /\ read SP s = sp /\ live s /\
           (!j. j<4 ==> read(memory :> bytes(inputs j,len)) s = (M:num->num) j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+stop) /\ live_out s /\
           (!j. j<4 ==> read(memory :> wbytes(word_add ctx (word(200*j)))) s = keccak_squeeze n (state j)) /\
           (!j. j<4 ==> read(memory :> bytes(outputs j,size)) s = mldsa_rv32_squeeze_blocks r (state j) n) /\
           read events s = APPEND delta e /\ memaccess_inbounds delta rr wr)
      (regs ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt = vsubst[num depth,`depth:num`] stmt in
  let guard,q = dest_imp stmt in
  let delta,run = dest_exists q in
  let stmt = mk_imp(guard,mk_exists(delta,list_mk_forall
    ([`e:(32 address_uarch_event)list`;`M:num->num`;`cp:num`;`rb:num`],run))) in
  let public = [sp] @ (if matrix then [seed] else []) @ [`pc:num`] in
  let stmt = list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],mk_imp(`memset_full_contract mf ea el ev`,list_mk_forall(public,stmt))) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open sampler SHAKE theorem" in
  let flat = DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let ar = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;WORD_ADD_0] in
  let norm th = REWRITE_RULE ar (CONV_RULE flat th) in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n o norm) th in
  let base = `base:int32` and top = `word_add base (word 336):int32` in
  let at t = vsubst[top,sp] t in
  let cv t = rhs(concl((REWRITE_CONV ar THENC DEPTH_CONV NUM_RED_CONV) (at t))) in
  let sub k = WORD_RULE (vsubst[top,`incoming:int32`;num k,`k:num`;addr base (336-k),`p:int32`]
    `word_sub incoming (word k):int32=p`) in
  let stack = [sub 336;sub 48] in
  let ac = (absorb_call-first)/4+1 in
  let sc = ac+1+(sqcall-absorb_call)/4 in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_sampler_shake_" ^ string_of_int first) (first,sqcall+4) in
  let enter = RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS in
  let imports = [`cp:num`;`val(mf:int32)`;`rb:num`] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(witness "absorb" o MATCH_MP (SPEC_ALL absorb)) THEN witness "squeeze" squeeze THEN
    WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC base THEN MAP_EVERY X_GEN_TAC (tl public) THEN
    REWRITE_TAC(stack @ [ALL;NONOVERLAPPING_CLAUSES]) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    CONV_TAC flat THEN REWRITE_TAC(ar @ [KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`val(mf:int32)`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN enter THEN
    SUBGOAL_THEN (vsubst [cv ctx,`ctx:int32`] `aligned 4 (ctx:int32)`) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--(ac-1)) THEN RV32_JALR_STEP_TAC exec
      (vsubst[num absorb_entry,`k:num`] `word(pc+k):int32`) ac THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(stack @ ar @ [MULT_CLAUSES;KECCAK_READ_STATE]) exec "absorb"
      [`read events s`;cv ctx;cv inputs;num len;`M:num->num`;`pc:num`;`cp:num`;`rb:num`;top;`read RA s`] (ac+1) THEN
    RV32_IMAGE_STEPS_TAC exec ((ac+2)--(sc-1)) THEN RV32_JALR_STEP_TAC exec
      (vsubst[num squeeze_entry,`k:num`] `word(pc+k):int32`) sc THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(stack @ ar @ [MULT_CLAUSES;KECCAK_READ_STATE]) exec "squeeze"
      ([`read events s`;cv ctx;cv outputs;num count;active;`pc:num`] @ imports @ [top;`read RA s`]) (sc+1) THEN
    RULE_ASSUM_TAC(REWRITE_RULE stack) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_UNIFORM_4X_INITIAL_SHAKE  = assuming_proofs (fun () ->
  mldsa_rv32_sampler_initial true 0x742c 0x7448 0x7470 5);;

let MLDSA44_ETA_4X_INITIAL_SHAKE  = assuming_proofs (fun () ->
  mldsa_rv32_sampler_initial false 0x8060 0x807c 0x80a0 1);;

let MLDSA65_ETA_4X_INITIAL_SHAKE  = assuming_proofs (fun () ->
  mldsa_rv32_sampler_initial false 0xc72c 0xc748 0xc770 2);;

let MLDSA87_ETA_4X_INITIAL_SHAKE  = assuming_proofs (fun () ->
  mldsa_rv32_sampler_initial false 0x10b6c 0x10b88 0x10bac 1);;
