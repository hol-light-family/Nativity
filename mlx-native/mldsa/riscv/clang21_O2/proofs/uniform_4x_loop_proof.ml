(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_loop_spec.ml";;

let MLDSA_UNIFORM_ACTIVE_ROUNDS = prove
 (MLDSA_UNIFORM_ACTIVE_ROUNDS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_rv32_uniform_active;mldsa_rv32_uniform_rounds;LET_DEF;LET_END_DEF;MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN STRIP_TAC THEN ASM_SIMP_TAC[MLDSA_UNIFORM_LANE_ACTIVE] THEN ARITH_TAC);;

let MLDSA_UNIFORM_ROUNDS_RESULT = prove
 (MLDSA_UNIFORM_ROUNDS_RESULT_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mldsa_rv32_uniform_words;mld_poly_uniform] THEN MATCH_MP_TAC MLDSA_UNIFORM_STREAM_DONE THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[mldsa_rv32_uniform_rounds;LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `j=0 \/ j=1 \/ j=2 \/ j=3` (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_ARITH_TAC);;

let MLDSA_UNIFORM_4X_REFILL_LOOP  =
  let sp=`sp:int32` and pc=`pc:num` and a=`a:num->int32` and m=`M:num->num` and i=`i:num` in
  let it=SPECL [sp;pc;a;m;i] MLDSA_UNIFORM_4X_REFILL_ITERATION in
  let guard=fst(dest_imp(concl it)) in
  let rr=`[word_sub sp (word 336):int32,4632;word(pc + rodata_mld_KeccakF_RoundConstants),192]` and
      wr=`[word_sub sp (word 336):int32,336;word_add sp (word 60),4236;
           (a:num->int32) 0,1024;a 1,1024;a 2,1024;a 3,1024]` in
  let bind=vsubst[guard,`layout:bool`;rr,`rr:(int32#num)list`;wr,`wr:(int32#num)list`] in
  let stmt=list_mk_forall([sp;pc;a;m],bind
   `layout /\ (!j. j<4 ==> mld_rej_uniform_terminates(mld_shake128_stream 34 (M j))) /\ mldsa_rv32_uniform_active M 0 ==>
    ?delta. !e cp ms rb. ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
         read PC s=word(pc+0x7658) /\ mldsa_rv32_uniform_loopstate sp a M 0 s /\ read events s=e)
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
         read PC s=word(pc+0x7830) /\ mldsa_rv32_uniform_loopstate sp a M (mldsa_rv32_uniform_rounds M) s /\
         read events s=APPEND delta e /\ memaccess_inbounds delta rr wr)
    (mldsa_rv32_uniform_frame sp a)`) in
  let inv=bind `\i s:riscvstate. mldsa_rv32_uniform_loopstate sp a M i s /\
            read events s=APPEND (ENUMERATEL i delta) e /\ memaccess_inbounds (ENUMERATEL i delta) rr wr` in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open sampler loop" in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (fun th->MP_TAC(GEN i (MATCH_MP it th))) STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `delta:num->(32 address_uarch_event)list` (LABEL_TAC "round")) THEN
    ABBREV_TAC `k=mldsa_rv32_uniform_rounds M` THEN
    SUBGOAL_THEN `!i. mldsa_rv32_uniform_active M i <=> i<k` (LABEL_TAC "active") THENL
     [GEN_TAC THEN EXPAND_TAC "k" THEN MATCH_MP_TAC MLDSA_UNIFORM_ACTIVE_ROUNDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    EXISTS_TAC `ENUMERATEL k (delta:num->(32 address_uarch_event)list)` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mldsa_rv32_uniform_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_UP2_TAC `k:num` `pc+0x7658` `pc+0x7830` inv THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LT_REFL];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ENUMERATEL;APPEND;memaccess_inbounds_def;ALL];
      X_GEN_TAC i THEN STRIP_TAC THEN REMOVE_THEN "round" (MP_TAC o
        REWRITE_RULE[mldsa_rv32_uniform_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] o SPECL
        [i;`APPEND (ENUMERATEL i (delta:num->(32 address_uarch_event)list)) e`;`cp:num`;`ms:num`;`rb:num`]) THEN
      MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[SUBSUMED_REFL] THEN BETA_TAC THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i+1<k` THEN ASM_REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC] THEN
        DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
