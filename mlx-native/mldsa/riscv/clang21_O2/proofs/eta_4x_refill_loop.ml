(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rounds_spec.ml";;

let mldsa_rv32_eta_refill_loop eta entry finish iter =
  let num=mk_small_numeral and sp=`sp:int32` and pc=`pc:num` and a=`a:num->int32` and d=`D:num->bool list` in
  let m=`M:num->num` and i=`i:num` and start=`start:num` in
  let it=SPECL[sp;pc;a;d;`start+i`]iter in let layout=lhand(concl it) in
  let bind=vsubst[layout,`layout:bool`;num eta,`eta:num`;num entry,`entry:num`;num finish,`finish:num`;
    num(if eta=2 then 2168 else 2552),`total:num`;num(if eta=2 then 1808 else 2192),`upper:num`] in
  let rr=bind `[word_sub sp (word 336):int32,total;word(pc + rodata_mld_KeccakF_RoundConstants),192]` and wr=bind
    `[word_sub sp (word 336):int32,336;word_add sp (word 24),upper;(a:num->int32) 0,1024;a 1,1024;a 2,1024;a 3,1024]` in
  let bind t=bind(vsubst[rr,`rr:(int32#num)list`;wr,`wr:(int32#num)list`]t) in
  let stmt=list_mk_forall([sp;pc;a;d;start],bind `layout /\ start<mldsa_rv32_eta_rounds D ==>
    ?trace. !M e cp ms rb. (!j. j<4 ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (M j)) /\
      mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (M j))=D j) ==>
    ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+entry) /\ mldsa_rv32_eta_loopstate eta sp a D M start s /\ read events s=e)
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+finish) /\ mldsa_rv32_eta_loopstate eta sp a D M (mldsa_rv32_eta_rounds D) s /\
          read events s=APPEND trace e /\ memaccess_inbounds trace rr wr)
     (mldsa_rv32_eta_frame eta sp a)`) in
  let inv=bind `\i s:riscvstate. mldsa_rv32_eta_loopstate eta sp a D M (start+i) s /\
     read events s=APPEND (ENUMERATEL i delta) e /\ memaccess_inbounds (ENUMERATEL i delta) rr wr` in
  let frame=[mldsa_rv32_eta_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta refill loop" in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th->MP_TAC(GEN i (MATCH_MP it th))) ASSUME_TAC) THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `delta:num->(32 address_uarch_event)list` (LABEL_TAC "round")) THEN
    ABBREV_TAC `k=mldsa_rv32_eta_rounds D-start` THEN EXISTS_TAC `ENUMERATEL k (delta:num->(32 address_uarch_event)list)` THEN
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "seeds") THEN
    SUBGOAL_THEN `start+k=mldsa_rv32_eta_rounds D /\ 0<k` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `!j. mldsa_rv32_eta_active D (start+j) <=> j<k` (LABEL_TAC "active") THENL
     [GEN_TAC THEN USE_THEN "seeds" (SUBST1_TAC o MATCH_MP(SPECL[num eta;m;d;`start+j`] MLDSA_ETA_ACTIVE_ROUNDS)) THEN
      ASM_ARITH_TAC;ALL_TAC] THEN
    REWRITE_TAC frame THEN ENSURES_WHILE_UP2_TAC `k:num` (bind `pc+entry`) (bind `pc+finish`) inv THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES;ENUMERATEL;APPEND;memaccess_inbounds_def;ALL];
      X_GEN_TAC i THEN STRIP_TAC THEN
      USE_THEN "seeds" (fun seeds->REMOVE_THEN "round" (MP_TAC o REWRITE_RULE(ADD_ASSOC::frame) o C MATCH_MP seeds o SPECL
       [i;m;`APPEND (ENUMERATEL i (delta:num->(32 address_uarch_event)list)) e`;`cp:num`;`ms:num`;`rb:num`])) THEN
      MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[SUBSUMED_REFL] THEN BETA_TAC THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_CASES_TAC `i+1<k` THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC]) THEN
        ASM_REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
