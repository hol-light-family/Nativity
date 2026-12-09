(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

(* Hash the complete reconstructed public key. The SHAKE input and
   stored tr are bound after the trace witness. Only the final validity
   bit contributes to the event for the conditional branch. *)
let mldsa_pk_from_sk_check_tr entry site head yes pklen hashpos cmp decide =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n pklen,`pklen:num`;n hashpos,`dst:num`;n(hashpos+64),`stored:num`;
    n yes,`yes:num`;n(head+80),`no:num`] in
  let ar=[WORD_RULE `word_sub (word_add base (word 560)) (word 560):int32=base`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;WORD_ADD_0] in
  let exec=MLDSA_SIGNING_EXEC ("pk_from_sk_check_tr_"^string_of_int entry) (entry,head+80) in
  let ip i=vsubst[n i,`i:num`] `word(pc+i):int32` and loc i=vsubst[n i,`i:num`] `word_add base (word i):int32` in
  let top=loc 560 and dst=loc(560+hashpos) and stored=loc(560+hashpos+64) in
  let h=(site-entry)/4+1 and j=(head-entry)/4+1 in
  let st i=mk_var("s"^string_of_int i,`:riscvstate`) in
  let read r i=list_mk_icomb "read" [r;st i] in
  let events=read `events:(riscvstate,(32 address_uarch_event)list)component` in
  let imports=[`mc:num`;`val(mf:int32)`;`rb:num`] and f=at `mld_shake256_byte pklen B` in
  let d=list_mk_icomb "mldsa_verify_diff"[`tr:num->byte`;f;`64`] in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE ar in
  let delta=vsubst[dst,`out:int32`;stored,`stored:int32`;top,`sp:int32`;n head,`head:num`;n site,`site:num`;n(site+4),`ret:num`;
    n(head+76),`br:num`] (at `CONS (EventJump(word(pc+br),word(if ok then pc+yes else pc+no),ok))
      (APPEND (ENUMERATEL 64 (mldsa_pk_from_sk_cmp_events head 64 stored out pc))
       (APPEND (trace out 64 (pk:int32) (pklen:num) pc (sp:int32) (word(pc+ret):int32)) [EventJump(word(pc+site),word(pc + mldsa_shake256),T)]))`) in
  prove(at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk ok. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
     PAIRWISE nonoverlapping [word_sub sp (word 560),560;word_add sp (word dst),64;word_add sp (word stored),64] /\
     ALLPAIRS nonoverlapping [word_sub sp (word 560),560;word_add sp (word dst),64] [word pc,libmldsa_size;ea,el;pk,pklen] ==>
     ?delta. !e r m n1 n2 tr B mc rb.
      (ok <=> (word_zx(word_xor r m):byte=word 0) /\ (word_zx(word_or n1 n2):byte=word 0) /\
               mldsa_verify_diff tr (mld_shake256_byte pklen B) 64=word 0) ==>
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc (val mf) rb) /\
            read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=pk /\
            read S2 s=r /\ read S5 s=m /\ read S3 s=n1 /\ read S4 s=n2 /\
            read(memory :> bytes(pk,pklen)) s=B /\
            (!i. i<64 ==> read(memory :> bytes8(word_add (word_add sp (word stored)) (word i))) s=tr i) /\
            read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=word(if ok then pc+yes else pc+no) /\ read events s=APPEND delta e /\
            memaccess_inbounds delta [word_sub sp (word 560),560;word_add sp (word dst),128;pk,pklen;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
                                     [word_sub sp (word 560),560;word_add sp (word dst),64])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S7] ,, MAYCHANGE [memory :> bytes(word_sub sp (word 560),560);memory :> bytes(word_add sp (word dst),64)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th->let rule=MATCH_MP(SPEC_ALL MLDSA_SHAKE256_SHORT_OUTPUT_IMAGE_FULL) th in
      X_CHOOSE_THEN(fst(dest_exists(concl rule))) (LABEL_TAC "hash") rule) THEN
    X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 560 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`pk:int32`;`ok:bool`] THEN
    REWRITE_TAC(ar@[PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN EXISTS_TAC delta THEN ASM_CASES_TAC `ok:bool` THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "valid" o SYM) THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN RV32_IMAGE_STEPS_TAC exec (1--(h-1)) THEN
      RV32_JALR_STEP_TAC exec (ip (layout "mldsa_shake256")) h THEN
    MLDSA_SPONGE_CALL_TAC ~simps:ar exec "hash" [`read events s`;dst;`64`;`pk:int32`;n pklen;`B:num`;`pc:num`;`mc:num`;`rb:num`;top;ip(site+4)] (h+1) THEN
    FIRST_ASSUM(ASSUME_TAC o norm o REWRITE_RULE[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] o check(fun th->is_eq(concl th) && is_comb(rhs(concl th)) &&
      fst(strip_comb(rhs(concl th)))=`num_of_bytelist`)) THEN
    RV32_IMAGE_STEPS_TAC exec ((h+2)--j) THEN
    MP_TAC(norm(SPECL[events j;`pc:num`;stored;dst;`tr:num->byte`;f] cmp)) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(j+1)) THEN
    REMOVE_THEN "valid" (MP_TAC o MATCH_MP(SPECL[events(j+1);`pc:num`;read `A0` (j+1);`m:int32`;`n1:int32`;`n2:int32`;`r:int32`;d;`ok:bool`] decide) o SYM) THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int(j+2)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
