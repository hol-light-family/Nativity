(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_iteration_events_44_spec.ml";;

let rv32_mldsa44_loop_live = new_definition
 `rv32_mldsa44_loop_live data last ok sig answer past rs ws i s <=>
    data s /\ (i=SUC last /\ ok ==> read(memory :> bytes(sig,2420)) s=answer) /\
    memaccess_inbounds (past i) rs ws`;;

(* The event history uses only the released trace of each reached
   attempt. The saved signature is needed only after the final success. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ITERATIONS  = assuming_proofs (fun () ->
  let sk=`sk:num->byte` and mu=`mu:num` and rnd=`rnd:num` and i=`i:num` in
  let mat,s1,s2,t0,seed,_,_=mldsa_sign44_model sk mu rnd i in
  let d=`mld_sign_declass_44 sk mu rnd` and last=`rv32_mldsa44_last(mld_sign_declass_44 sk mu rnd)` in
  let ok=`mld_sign_ok_44 sk mu rnd` and answer=`num_of_bytelist(list_of_seq (mld_sign_sig_44 sk mu rnd) 2420)` in
  let f=`\i:num. rv32_mldsa44_iteration_trace mc mf ea el ev sp sig pc rb` in
  let h e=list_mk_icomb "rv32_mldsa44_loop_history" [`pc:num`;f;d;e] in
  let past=h `[]:(32 address_uarch_event)list` in
  let rs=`[sig:int32,2420;sp,0xac40;word_sub sp (word 4464),4464;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]`
  and ws=`[sig:int32,2420;word_add sp (word 0x7120),15136;word_sub sp (word 4464),4464]` in
  let static=[`pc:num`;`sp:int32`;`sig:int32`;`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let data=list_mk_comb(`rv32_mldsa44_iteration_data`,static@[mat;s1;s2;t0;seed;mu]) in
  let live=list_mk_icomb "rv32_mldsa44_loop_live" [data;last;ok;`sig:int32`;answer;past;rs;ws] in
  let frame=`MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S10;S11] ,,
    MAYCHANGE [memory :> bytes(sig,2420);memory :> bytes(word_add sp (word 0x7120),15136);memory :> bytes(word_sub sp (word 4464),4464)]` in
  let at=vsubst[data,`data:riscvstate->bool`;rs,`rs:(int32#num)list`;ws,`ws:(int32#num)list`;past,`past:num->(32 address_uarch_event)list`;
    d,`D:num->num#num#(num->int32)#(num->byte)`;last,`last:num`;frame,`frame:riscvstate->riscvstate->bool`;ok,`ok:bool`;answer,`answer:num`] in
  let ext=[`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let args=[`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`;sk;mu;rnd;`e:(32 address_uarch_event)list`] in
  let layout=`aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 (sp:int32) /\ aligned 4 (mc:int32) /\ aligned 4 (mf:int32) /\
      PAIRWISE nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 4464),4464] /\
      ALLPAIRS nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 4464),4464] [word pc,libmldsa_size;ea,el]` in

  let exec=MLDSA_SIGNING_EXEC "sign_iterations_44" (0xa238,0xa23c) in
  let di=mk_comb(d,i) in let first t=list_mk_icomb "FST" [t] and rest t=list_mk_icomb "SND" [t] in
  let tag=first(rest di) and hash=first di and dx=first(rest(rest di)) and db=rest(rest(rest di)) in
  let state s=mk_var(s,`:riscvstate`) in
  let stmt=list_mk_forall(ext,mk_imp(`memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev`,
    list_mk_forall(args,mk_imp(mk_conj(layout, mk_forall(i,vsubst[hash,`c:num`;last,`last:num`]
      `i<=last ==> rv32_mldsa44_sign_challenge pc sp mc mf rb ea el ev c`)),
      at `ensures riscv
       (\s. rv32_mldsa44_loop_head pc 0 e s /\ data s)
       (\s. rv32_mldsa44_loop_exit pc (~ok) (APPEND (past (SUC last)) e) s /\
            data s /\ (ok ==> read(memory :> bytes(sig,2420)) s=answer) /\ memaccess_inbounds (past (SUC last)) rs ws) frame`)))) in
  if frees stmt<>[] then failwith(String.concat ", " (map (fun t->string_of_term t^" : "^string_of_type(type_of t)) (frees stmt))) else
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPECL [`pc:num`;sk;mu;rnd;f;`e:(32 address_uarch_event)list`;live;frame]
      MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MAYCHANGE_IDEMPOT_TAC;
        REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;rv32_mldsa44_retry_frame] THEN SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [i;state "s";state "s'"] THEN REWRITE_TAC[rv32_mldsa44_loop_live] THEN STRIP_TAC THEN
        FIRST_ASSUM(fun hyp->let move=MATCH_MP (SPECL (static@[mat;s1;s2;t0;seed;mu;state "s";state "s'"]) MLDSA_SIGN44_DECISION_PRESERVES) hyp in
          ASM_REWRITE_TAC[CONJUNCT1 move;CONJUNCT2 move]);
        X_GEN_TAC i THEN DISCH_TAC THEN
        let reached=MATCH_MP (SPECL[sk;mu;rnd;i] MLDSA_SIGN44_REACHED_RELEASE) (ASSUME(at `i<=last`)) in
        let bound=CONJUNCT1(MATCH_MP (SPECL[sk;mu;rnd;i] MLDSA_SIGN44_REACHED_TAG) (ASSUME(at `i<=last`))) in
        ASSUME_TAC bound THEN
        SUBGOAL_THEN `i<mld_max_signing_attempts 4` ASSUME_TAC THENL
         [MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC d MLDSA_SIGN44_LAST))) THEN ASM_ARITH_TAC;ALL_TAC] THEN
        SUBGOAL_THEN (mk_eq(rhs(concl reached),mk_pair(hash,mk_pair(tag,mk_pair(dx,db))))) ASSUME_TAC THENL
         [REWRITE_TAC[GSYM reached;PAIR];ALL_TAC] THEN
        USE_THEN "ext" (fun hyp->
          let step=SPECL ([`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`;hash;tag;dx;db])
            (MATCH_MP (SPECL ext MLDSA_SIGN44_ATTEMPT_EVENTS) hyp) in
          MP_TAC step THEN ANTS_TAC THENL
           [ASM_SIMP_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES];DISCH_THEN(LABEL_TAC "step")]) THEN
        REWRITE_TAC[rv32_mldsa44_loop_live;rv32_mldsa44_iteration_data;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN

        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rv32_mldsa44_loop_head] o
          check(fun h->name_of(fst(strip_comb(concl h)))="rv32_mldsa44_loop_head")) THEN
        RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
        REMOVE_THEN "step" (MP_TAC o SPECL (mk_comb(h `e:(32 address_uarch_event)list`,i)::i::seed::mu::[mat;s1;s2;t0])) THEN
        ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
        RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state "s1") THEN
        ENSURES_FINAL_STATE_TAC THEN
        REWRITE_TAC[rv32_mldsa44_loop_history;MEMACCESS_INBOUNDS_APPEND;MLDSA_SIGN44_DECISION_BOUNDS;rv32_mldsa44_iteration_trace;SUC_INJ] THEN
        ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN (mk_eq(tag,`13`)) ASSUME_TAC THENL
         [ASM_REWRITE_TAC[MLDSA_SIGN44_DECLASS_OK];ALL_TAC] THEN
        FIRST_ASSUM(ASSUME_TAC o C MP (ASSUME(mk_eq(tag,`13`)))) THEN
        FIRST_ASSUM(fun h->if is_eq(concl h) && lhs(concl h)=i then
          let okth=ASSUME ok in REWRITE_TAC[MATCH_MP (SPECL[sk;mu;rnd;i] MLDSA_SIGN44_LAST_SIGNATURE) (CONJ h okth)]
          else failwith "last") THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[rv32_mldsa44_loop_live;ARITH_RULE `~(0=SUC n)`;CONJUNCT1 rv32_mldsa44_loop_history;
        memaccess_inbounds_def;ALL] THEN
      let tail=SPECL [`pc:num`;f;d;`e:(32 address_uarch_event)list`;mk_comb(`SUC`,last)] MLDSA_SIGN44_HISTORY_SUFFIX in
      CONV_TAC(LAND_CONV (ONCE_DEPTH_CONV (fun t->if aconv t (lhs(concl tail)) then tail else failwith "event suffix"))) THEN REWRITE_TAC[]]));;
