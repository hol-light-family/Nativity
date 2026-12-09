(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_byte_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_buffer_spec.ml";;

let mldsa_rv32_eta_iter = new_definition
 `mldsa_rv32_eta_iter head high guard finish exit len pc (a:int32) (src:int32) off D i =
    let ip = \x. word(pc+x):int32 in
    let n=mldsa_rv32_eta_count off D i in let k=mldsa_rv32_eta_count off D (i+1) in
    let inner=mldsa_rv32_eta_byte_events pc (head+8) high guard finish (word_add src (word i)) a n (EL (2*i) D) (EL (2*i+1) D) in
    let tail=if 255<k then [EventJump(ip finish,ip exit,T)] else
      APPEND (if i+1<len \/ finish+12=exit then [] else [EventJump(ip(finish+12),ip exit,T)])
       [EventJump(ip(finish+8),(if i+1<len then ip head else ip(finish+12)),(i+1<len));EventJump(ip finish,ip(finish+4),F)] in
    APPEND tail inner`;;

(* Every loop copies its byte index, reads the byte at base+index+disp,
   and tests the updated coefficient count before the buffer limit. The
   first refill lane has an additional jump when the buffer runs out. *)
let mldsa_rv32_eta_pass eta head exit len disp base old limit raw ctr cand =
  let num=mk_small_numeral and reg r=mk_mconst(r,`:(riscvstate,int32)component`) in
  let high=head+8+(if eta=2 then 52 else 32) in
  let guard=high+(if eta=2 then 4 else 0) and finish=high+(if eta=2 then 52 else 32) in
  let s=`s:riscvstate` and a=`a:int32` and src=`src:int32` and i=`i:num` and g=`g:num` and b=`b:num->byte` in
  let body=rand(concl(SPEC_ALL cand)) in let _,args=strip_comb body in
  let _,pre=dest_abs(el 1 args) in
  let getreg t=let f,args=strip_comb(lhs t) in if f=`read:((riscvstate,int32)component)->riscvstate->int32`
    then hd args else failwith "register" in
  let eqs=filter(fun t->can getreg t && is_const(getreg t) && not(mem(getreg t)[`PC`;reg raw;reg ctr]))
    (conjuncts(rhs(concl(DEPTH_CONV BETA_CONV pre)))) in
  let bind=vsubst[num eta,`eta:num`;num head,`head:num`;num exit,`exit:num`;num len,`len:num`;num(len-1),`last:num`;num disp,`disp:num`;
    reg raw,`pos:(riscvstate,int32)component`;reg ctr,`ctr:(riscvstate,int32)component`;reg base,`base:(riscvstate,int32)component`;
    reg limit,`lim:(riscvstate,int32)component`] in
  let fixed=mk_abs(s,list_mk_conj(eqs @ [bind `read base (s:riscvstate)=word_sub src (word disp):int32`;bind `read lim (s:riscvstate)=word last:int32`])) in
  let frame=el 3 args in
  let rs=dest_list(find_term (fun t->is_list t && type_of t= `:((riscvstate,int32)component)list` && mem `PC` (dest_list t)) frame) in
  let es=list_mk_icomb "mldsa_rv32_eta_iter" [num head;num high;num guard;num finish;num exit;num len;`pc:num`;a;src;`off:num`;`D:bool list`] in
  let hist t=list_mk_icomb "ENUMERATEL" [t;es] in
  let build tm=vsubst[fixed,`fixed:riscvstate->bool`;hist i,`h:(32 address_uarch_event)list`;
    mk_list(setify(reg old::rs),`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] (bind tm) in
  let cnt=`mldsa_rv32_eta_count off D i` and cnt'=`mldsa_rv32_eta_count off D (i+1)` in
  let norm=REWRITE_RULE[LET_DEF;LET_END_DEF;WORD_SUB_0] in
  let parts=build `fixed s /\ read ctr s=word(mldsa_rv32_eta_count off D i):int32 /\
      read(memory :> bytes(src,len)) s=B /\
      read(memory :> bytes(word_add a (word(4*off)),4*LENGTH(mldsa_rv32_eta_words eta off b (2*i)))) s=
        num_of_wordlist(mldsa_rv32_eta_words eta off b (2*i)) /\
      read events s=APPEND h e /\ memaccess_inbounds h [src,len] [word_add a (word(4*off)),4*(256-off)]` in
  let inv=list_mk_abs([i;s],mk_conj(bind `i<g ==> read pos (s:riscvstate)=(word i:int32)`,parts)) in
  let stmt=build `aligned 4 (word pc:int32) /\ aligned 4 a /\ off<256 /\
    nonoverlapping (a,1024) (word pc,libmldsa_size) /\ nonoverlapping (a,1024) (src,len) ==>
    let b=mldsa_rv32_buffer_byte B in let D=mld_rej_eta_declass eta 256 off b len in let g=LENGTH D DIV 2 in
    ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(pc+head) /\ fixed s /\ read pos s=(word 0:int32) /\ read ctr s=(word off:int32) /\
          read(memory :> bytes(src,len)) s=B /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\ read ctr s=word(mld_rej_eta_ctr eta 256 off b len):int32 /\
          read(memory :> bytes(word_add a (word(4*off)),4*LENGTH(mldsa_rv32_eta_words eta off b (2*g)))) s=
            num_of_wordlist(mldsa_rv32_eta_words eta off b (2*g)) /\
          read events s=APPEND (H g) e /\ memaccess_inbounds (H g) [src,len] [word_add a (word(4*off)),4*(256-off)])
     (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add a (word(4*off)),4*(256-off))])` in
  let stmt=let term=rhs(concl(REWRITE_CONV[LET_DEF;LET_END_DEF;WORD_SUB_0]stmt)) in
    let df=bind `mld_rej_eta_declass eta 256 off (mldsa_rv32_buffer_byte B) len` in
    let h=vsubst[df,`D:bool list`] (mk_abs(i,hist i)) in
    list_mk_forall([`pc:num`;`e:(32 address_uarch_event)list`;a;src;`B:num`;`off:num`],
      vsubst[h,`H:num->(32 address_uarch_event)list`] term) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta pass statement" in
  let exec=MLDSA_SIGNING_EXEC ("eta_pass_"^string_of_int head) (head,exit) in
  let count=[num eta;`256`;`off:num`;b;num len] in
  let key=bind `off+LENGTH(mldsa_rv32_eta_words eta off b (2*i))` in
  let key'=vsubst[`i+1`,i] key in
  let holstep=norm(SPECL[`s3:riscvstate`;a;num eta;`off:num`;b;i] MLDSA_ETA_BUFFER_STEP) in
  let kreg=bind `read ctr (s3:riscvstate)=word(mldsa_rv32_eta_count off D (i+1)):int32` in
  let bounds=bind `i<len /\ off+LENGTH(mld_rej_eta_list eta b (2*i))<256` in
  let zero=bind `mldsa_rv32_eta_count off D 0=off` in
  let width=bind `val(word i:int32)=i /\ (i<last <=> i+1<len)` in
  let lo=bind `mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i))` and hi=bind `mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i+1))` in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY ABBREV_TAC [`b=mldsa_rv32_buffer_byte B`;bind `D=mld_rej_eta_declass eta 256 off b len`;bind `g=mld_rej_eta_bytes eta 256 off b len`] THEN
    MP_TAC(SPECL[num eta;`off:num`;b;num len;g;`D:bool list`] MLDSA_ETA_PASS_DECISIONS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL(count@[g]) MLD_REJ_ETA_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN `0<g` ASSUME_TAC THENL [MP_TAC(SPECL count MLD_REJ_ETA_BYTES_POS) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN zero ASSUME_TAC THENL
     [REWRITE_TAC[mldsa_rv32_eta_count;MULT_CLAUSES;SUB_LIST_CLAUSES;FILTER;LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `(2*g) DIV 2=g`] THEN
    ENSURES_WHILE_UP2_TAC g (bind `pc+head:num`) (bind `pc+exit:num`) inv THEN REPEAT CONJ_TAC THENL
    [ASM_ARITH_TAC;
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
     ASM_REWRITE_TAC[mldsa_rv32_eta_words;mld_rej_eta_list;list_of_seq;FILTER;MAP;SUB_LIST_CLAUSES;LENGTH;num_of_wordlist;
       MULT_CLAUSES;ADD_CLAUSES;ENUMERATEL;APPEND;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;memaccess_inbounds_def;ALL;WORD_SUB_0] THEN
     ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
     X_GEN_TAC i THEN STRIP_TAC THEN SUBGOAL_THEN bounds STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
     MP_TAC(SPECL(count@[g;i]) MLD_REJ_ETA_BYTES_NEXT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     MAP_EVERY (fun (k,z)->SUBGOAL_THEN(mk_eq(k,z)) ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `i<g ==> i<=g /\ i+1<=g`];ALL_TAC]) [cnt,key;cnt',key'] THEN
     SUBGOAL_THEN(mk_conj(mk_eq(`EL (2*i) (D:bool list)`,lo),mk_eq(`EL (2*i+1) (D:bool list)`,hi))) STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
     SUBGOAL_THEN width STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32];ALL_TAC] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN (mk_binop `(<):num->num->bool` key `256`) ASSUME_TAC THENL [REWRITE_TAC[MLDSA_ETA_WORDS_LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN (bind `off+LENGTH(mldsa_rv32_eta_words eta off b (2*(i+1)))<=256`) ASSUME_TAC THENL
      [REWRITE_TAC[MLDSA_ETA_WORDS_LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN (vsubst[key',`k:num`] `val(word k:int32)=k`) ASSUME_TAC THENL
      [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     SUBGOAL_THEN (bind `(i+1<g <=> i+1<len /\ off+LENGTH(mldsa_rv32_eta_words eta off b (2*(i+1)))<256)`) ASSUME_TAC THENL
      [REWRITE_TAC[MLDSA_ETA_WORDS_LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     DISCARD_ASSUMPTIONS_TAC(fun th->is_iff(concl th) && lhs(concl th)=`i+1<g` && free_in `mld_rej_eta_list` (rhs(concl th))) THEN
     SUBGOAL_THEN (bind `nonoverlapping (word_add a (word(4*off)):int32,4*LENGTH(mldsa_rv32_eta_words eta off b (2*i)))
      (word_add a (word(4*(off+LENGTH(mldsa_rv32_eta_words eta off b (2*i))))),4*(256-(off+LENGTH(mldsa_rv32_eta_words eta off b (2*i)))))`) ASSUME_TAC THENL
      [REWRITE_TAC[LEFT_ADD_DISTRIB;WORD_ADD;WORD_ADD_ASSOC] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
     ASM_REWRITE_TAC[WORD_SUB_0] THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1;2] THEN
     MP_TAC(SPECL[`s2:riscvstate`;src;num len;`B:num`;b;i] MLDSA_ETA_BUFFER_BYTE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     LABEL_TAC "candidate" cand THEN MLDSA_SIGNING_CALL_TAC ~simps:[LET_DEF;LET_END_DEF;WORD_SUB_0] exec "candidate"
       [`pc:num`;`read events s`;`word_add src (word i):int32`;a;key;b;i] 3 THEN
     W(fun(_,w)->if is_conj w || is_eq w then REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) else ALL_TAC) THEN
     MP_TAC holstep THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
     SUBGOAL_THEN kreg ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
     FIRST_ASSUM(fun th->if concl th=kreg then DISCARD_ASSUMPTIONS_TAC(fun old->is_eq(concl old) && lhs(concl old)=lhs kreg) THEN ASSUME_TAC th else failwith "counter") THEN
     FIRST_ASSUM(fun th->if concl th=mk_eq(cnt',key') then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th else failwith "next length") THEN
     ASM_CASES_TAC (mk_binop `(<):num->num->bool` `255` key') THENL [RV32_IMAGE_STEPS_TAC exec [4];
       ASM_CASES_TAC (bind `i+1<len`) THEN RV32_IMAGE_STEPS_TAC exec [4;5;6] THENL
       [ALL_TAC;if exit=finish+12 then ALL_TAC else RV32_IMAGE_STEPS_TAC exec [7]]] THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUB_0;ENUMERATEL_ADD1;mldsa_rv32_eta_iter;LET_DEF;LET_END_DEF;
       GSYM WORD_ADD;ARITH_RULE `n<256 <=> ~(255<n)`;APPEND;GSYM APPEND_ASSOC] THEN
     CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
     ASM_CASES_TAC lo THEN ASM_CASES_TAC hi THEN
     ASM_REWRITE_TAC[mldsa_rv32_eta_byte_events;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC] THEN
     CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
     REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC]) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUB_0] THEN
     SUBGOAL_THEN (bind `mldsa_rv32_eta_count off D g=mld_rej_eta_ctr eta 256 off b len`) (fun th->ASM_REWRITE_TAC[GSYM th]) THEN
     MP_TAC(SPECL count MLD_REJ_ETA_CTR) THEN ASM_REWRITE_TAC[GSYM MLDSA_ETA_WORDS_LENGTH] THEN ASM_MESON_TAC[LE_REFL]]);;

let MLDSA44_ETA_INITIAL_PASS_0  = assuming_proofs (fun () ->
  mldsa_rv32_eta_pass 2 0x80bc 0x8138 136 0 "S1" "A4" "A3" "A5" "S8" (el 0 MLDSA44_ETA_INITIAL_BYTES));;
