(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_frame_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reached_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_choose_events.ml";;

let mldsa_sign_wide_attempt_events name attempt =
  let pending=lhand(concl attempt) in
  let trace,events=mldsa_signing_choose_events name (MP attempt (ASSUME pending)) in
  trace,DISCH pending events;;

let mldsa_sign_wide_iteration_trace name attempt =
  let args=[`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`;`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`] in
  let d=`d:num#num#(num->int32)#(num->byte)` in
  let trace=fst(strip_comb(lhs(concl(SPEC_ALL attempt)))) in
  let first x=list_mk_icomb "FST" [x] and rest x=list_mk_icomb "SND" [x] in
  let body=list_mk_comb(trace,args@[first d;first(rest d);first(rest(rest d));rest(rest(rest d))]) in
  let ty=itlist (mk_fun_ty o type_of) (args@[d]) (type_of body) in
  let op=try mk_mconst(name,ty) with Failure _->mk_var(name,ty) in
  new_definition(mk_eq(list_mk_comb(op,args@[d]),body));;

let mldsa_sign_wide_iterations k l zbound rbound sigbytes start framebytes head entry ret tau clen bound
    declass ok_def sig_def declass_ok declassified preserves decision_bounds
    release tag_bound signature iteration_trace attempt_events =
  let n=mk_small_numeral and success=l+2*k+1 and pending=lhand(concl attempt_events) in
  let params=vsubst[n k,`k:num`;n l,`l:num`;n start,`start:num`;n(framebytes-start),`span:num`;
    n framebytes,`framebytes:num`;n sigbytes,`sigbytes:num`;n entry,`entry:num`;n ret,`ret:num`;
    n(start+1024),`choff:num`;n(framebytes-clen),`coff:num`;n tau,`tau:num`;n clen,`clen:num`] in
  let sk=`sk:num->byte` and mu=`mu:num` and rnd=`rnd:num` and i=`i:num` in
  let mat,s1,s2,t0,seed,_,_,_=mldsa_sign_wide_model declass sig_def sk mu rnd i in
  let args=[sk;mu;rnd] in
  let d=list_mk_comb(lhs(concl declass),args) in let last=list_mk_comb(`rv32_mldsa_sign_last`,[n bound;n success;d]) in
  let ok=list_mk_comb(lhs(concl ok_def),args) and sigfun=list_mk_comb(lhs(concl sig_def),args) in
  let answer=vsubst[sigfun,`sigfun:num->byte`;n sigbytes,`len:num`] `num_of_bytelist(list_of_seq sigfun len)` in
  let f=mk_abs(i,list_mk_comb(fst(strip_comb(lhs(concl(SPEC_ALL iteration_trace)))),
      [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`;`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`])) in
  let h e=list_mk_icomb "rv32_mldsa_wide_loop_history" [n l;n success;`pc:num`;`sp:int32`;f;d;e] in
  let past=h `[]:(32 address_uarch_event)list` in
  let rs=params `[sig:int32,sigbytes;sp,framebytes;word_sub sp (word 4480),4480;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]`
  and ws=params `[sig:int32,sigbytes;word_add sp (word start),span;word_sub sp (word 4480),4480]` in
  let static=[`pc:num`;`sp:int32`;`sig:int32`;`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let data=list_mk_comb(`rv32_mldsa_wide_iteration_data`,[n k;n l;n zbound;n rbound]@static@[mat;s1;s2;t0;seed;mu]) in
  let live=list_mk_icomb "rv32_mldsa_wide_loop_live" [n sigbytes;data;last;ok;`sig:int32`;answer;past;rs;ws] in
  let frame=params `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S6;S7;S8;S9;S10;S11] ,,
    MAYCHANGE [memory :> bytes(sig,sigbytes);memory :> bytes(word_add sp (word start),span);memory :> bytes(word_sub sp (word 4480),4480)]` in
  let at tm=vsubst[data,`data:riscvstate->bool`;rs,`rs:(int32#num)list`;ws,`ws:(int32#num)list`;past,`past:num->(32 address_uarch_event)list`;
    d,`D:num->num#num#(num->int32)#(num->byte)`;last,`last:num`;frame,`frame:riscvstate->riscvstate->bool`;ok,`ok:bool`;answer,`answer:num`] (params tm) in
  let ext=[`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let args=[`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`;sk;mu;rnd;`e:(32 address_uarch_event)list`] in
  let layout=params `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 (sp:int32) /\ aligned 4 (mc:int32) /\ aligned 4 (mf:int32) /\
      PAIRWISE nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480] /\
      ALLPAIRS nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480] [word pc,libmldsa_size;ea,el]` in

  let exec=MLDSA_SIGNING_EXEC ("sign_iterations_"^string_of_int k) (head,head+4) in
  let di=mk_comb(d,i) in let first t=list_mk_icomb "FST" [t] and rest t=list_mk_icomb "SND" [t] in
  let tag=first(rest di) and hash=first di and dx=first(rest(rest di)) and db=rest(rest(rest di)) in
  let state s=mk_var(s,`:riscvstate`) in
  let stmt=list_mk_forall(ext,mk_imp(`memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev`,
    list_mk_forall(args,mk_imp(mk_conj(layout, mk_forall(i,vsubst[hash,`c:num`;last,`last:num`]
      (params `i<=last ==> rv32_mldsa_sign_sampler_at entry ret choff coff tau clen pc sp mc mf rb ea el ev c`))),
      at `ensures riscv
       (\s. rv32_mldsa_wide_loop_head l pc sp 0 e s /\ data s)
       (\s. rv32_mldsa_wide_loop_exit l pc sp (~ok) (APPEND (past (SUC last)) e) s /\
            data s /\ (ok ==> read(memory :> bytes(sig,sigbytes)) s=answer) /\ memaccess_inbounds (past (SUC last)) rs ws) frame`)))) in
  if frees stmt<>[] then failwith(String.concat ", " (map (fun t->string_of_term t^" : "^string_of_type(type_of t)) (frees stmt))) else
  prove(mk_imp(pending,stmt),DISCH_THEN(fun response->
    let events=MP attempt_events response in
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPECL [`pc:num`;`sp:int32`;sk;mu;rnd;f;`e:(32 address_uarch_event)list`;live;frame]
      declassified)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MAYCHANGE_IDEMPOT_TAC;
        REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;rv32_mldsa_wide_retry_frame;ARITH] THEN SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [i;state "s";state "s'"] THEN REWRITE_TAC[rv32_mldsa_wide_loop_live] THEN STRIP_TAC THEN
        FIRST_ASSUM(fun hyp->let move=MATCH_MP (SPECL (static@[mat;s1;s2;t0;seed;mu;state "s";state "s'"]) preserves) hyp in
          ASM_REWRITE_TAC[CONJUNCT1 move;CONJUNCT2 move]);
        X_GEN_TAC i THEN DISCH_TAC THEN
        let reached=MATCH_MP (SPECL[sk;mu;rnd;i] release) (ASSUME(at `i<=last`)) in
        let within=CONJUNCT1(MATCH_MP (SPECL[sk;mu;rnd;i] tag_bound) (ASSUME(at `i<=last`))) in
        ASSUME_TAC within THEN
        SUBGOAL_THEN (params `i<mld_max_signing_attempts l`) ASSUME_TAC THENL
         [MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF;ARITH] (SPECL[n bound;n success;d] MLDSA_SIGN_LAST))) THEN REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
        SUBGOAL_THEN (mk_eq(rhs(concl reached),mk_pair(hash,mk_pair(tag,mk_pair(dx,db))))) ASSUME_TAC THENL
         [REWRITE_TAC[GSYM reached;PAIR];ALL_TAC] THEN
        USE_THEN "ext" (fun hyp->
          let step=SPECL ([`sp:int32`;`sig:int32`;`pc:num`;`rb:int32`;hash;tag;dx;db])
            (MATCH_MP (SPECL ext events) hyp) in
          MP_TAC step THEN ANTS_TAC THENL
           [ASM_SIMP_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES];DISCH_THEN(LABEL_TAC "step")]) THEN
        REWRITE_TAC[rv32_mldsa_wide_loop_live;rv32_mldsa_wide_iteration_data;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN

        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rv32_mldsa_wide_loop_head;rv32_mldsa_wide_loop_local;ARITH] o
          check(fun h->name_of(fst(strip_comb(concl h)))="rv32_mldsa_wide_loop_head")) THEN
        RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
        REMOVE_THEN "step" (MP_TAC o SPECL (mk_comb(h `e:(32 address_uarch_event)list`,i)::i::seed::mu::[mat;s1;s2;t0])) THEN
        ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
        RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state "s1") THEN
        ENSURES_FINAL_STATE_TAC THEN
        REWRITE_TAC[rv32_mldsa_wide_loop_history;MEMACCESS_INBOUNDS_APPEND;decision_bounds;iteration_trace;SUC_INJ] THEN
        ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN (mk_eq(tag,n success)) ASSUME_TAC THENL
         [ASM_REWRITE_TAC[declass_ok];ALL_TAC] THEN
        FIRST_ASSUM(ASSUME_TAC o C MP (ASSUME(mk_eq(tag,n success)))) THEN
        FIRST_ASSUM(fun h->if is_eq(concl h) && lhs(concl h)=i then
          let okth=ASSUME ok in REWRITE_TAC[MATCH_MP (SPECL[sk;mu;rnd;i] signature) (CONJ h okth)]
          else failwith "last") THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[rv32_mldsa_wide_loop_live;ARITH_RULE `~(0=SUC n)`;CONJUNCT1 rv32_mldsa_wide_loop_history;
        memaccess_inbounds_def;ALL] THEN
      let tail=SPECL [n l;n success;`pc:num`;`sp:int32`;f;d;`e:(32 address_uarch_event)list`;mk_comb(`SUC`,last)] MLDSA_SIGN_WIDE_HISTORY_SUFFIX in
      CONV_TAC(LAND_CONV (ONCE_DEPTH_CONV (fun t->if aconv t (lhs(concl tail)) then tail else failwith "event suffix"))) THEN REWRITE_TAC[]]));;
