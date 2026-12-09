(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

(* The carrier registers and the stride differ at level 65. All three
   callers squeeze one 136-byte block in each lane, including lanes
   whose coefficient buffers are already full. *)
let mldsa_rv32_eta_refill_shake level entry exit =
  let short=level<>65 and num=mk_small_numeral and s=`s:riscvstate` in
  let stride=if short then 160 else 288 in let total=336+1216+3*stride+136 in
  let inputs=(if short then [`S2`,`p:int32`;`T5`,`f0:int32`] else []) @ [`T4`,`f1:int32`;`T3`,`f2:int32`;`A1`,`f3:int32`] in
  let outputs=if short then [`S3`,`p:int32`;`S4`,`f0:int32`;`S2`,`f2:int32`] else [`S3`,`f2:int32`] in
  let read r v=mk_eq(list_mk_icomb "read" [r;s],v) and addr k=vsubst[num k,`k:num`] `word_add sp (word k):int32` in
  let sources=zip [`A6`;`A7`;if short then `T0` else `A3`] (map(fun j->addr(1216+stride*j))[1;2;3]) in
  let base=`word_sub sp (word 336):int32` in
  let regions= [base,`336`;addr 24,`8`;addr 32,`800`] @ map(fun j->addr(1216+stride*j),`136`)(0--3) in
  let writes=mk_list(map mk_pair regions,`:int32#num`) and mem=mk_list(map(fun(p,n)->vsubst[p,`p:int32`;n,`n:num`] `memory :> bytes(p,n)`)regions,`:(riscvstate,num)component`) in
  let regs=mk_list(map fst outputs,`:(riscvstate,int32)component`) in
  let bind=vsubst[num stride,`stride:num`;num total,`total:num`;num entry,`entry:num`;num exit,`exit:num`;
    writes,`wr:(int32#num)list`;mem,`ws:((riscvstate,num)component)list`;regs,`rs:((riscvstate,int32)component)list`;
    mk_abs(s,list_mk_conj(map(fun(r,v)->read r v)(inputs@sources))),`live:riscvstate->bool`;
    mk_abs(s,list_mk_conj(map(fun(r,v)->read r v)outputs)),`post:riscvstate->bool`] in
  let setup=bind `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 (sp:int32) /\
    nonoverlapping (word_sub sp (word 336),total) (word pc,libmldsa_size)` in
  let run=bind `ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ live s /\
         (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(32+200*j)))) s=(S:num->1600 word) j) /\ read events s=e)
    (\s. read PC s=word(pc+exit) /\ post s /\ read(memory :> bytes32(word_add sp (word 24))) s=f3 /\
         read(memory :> bytes32(word_add sp (word 28))) s=f1 /\
         (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(32+200*j)))) s=keccak_squeeze 1 (S j)) /\
         (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+stride*j)),136)) s=mldsa_rv32_squeeze_blocks 136 (S j) 1) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 336),total;word(pc + rodata_mld_KeccakF_RoundConstants),192] wr)
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt=list_mk_forall([`sp:int32`;`pc:num`],mk_imp(setup,mk_exists(`delta:(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`cp:num`;`ms:num`;`rb:num`;`S:num->1600 word`]@map snd inputs,run)))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open refill SHAKE" in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_refill_squeeze_"^string_of_int level) (entry,exit) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES] in
  let stack=WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32=base` in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let normalize th=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE ar (CONV_RULE flat th)) in
  let callee=MLDSA_NATIVE_SHAKE256X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let n=(exit-entry)/4 in
  prove(stmt,X_CHOOSE_THEN (mk_var("trace",type_of(fst(dest_exists(concl callee))))) (LABEL_TAC "squeeze" o normalize) callee THEN
    WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN GEN_TAC THEN REWRITE_TAC[stack] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC(ar@[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `aligned 4 (word_add base (word 368):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--(n-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_squeezeblocks):int32` n THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(stack::KECCAK_READ_STATE::ar) exec "squeeze"
      [`read events s`;`word_add base (word 368):int32`;bind `\j. word_add base (word(1552+stride*j)):int32`;`1`;`S:num->1600 word`;
       `pc:num`;`cp:num`;`ms:num`;`rb:num`;`word_add base (word 336):int32`;`read RA s`] (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
