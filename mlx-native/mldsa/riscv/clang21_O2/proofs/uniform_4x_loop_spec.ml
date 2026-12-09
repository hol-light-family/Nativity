(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_iteration_spec.ml";;

let mldsa_rv32_uniform_rounds = new_definition
 `mldsa_rv32_uniform_rounds (M:num->num) =
   let k = \j. mld_poly_uniform_nblocks(mld_shake128_stream 34 (M j)) in MAX (MAX (k 0) (k 1)) (MAX (k 2) (k 3))`;;

let MLDSA_UNIFORM_ACTIVE_ROUNDS_STMT =
 `!M i. (!j. j<4 ==> mld_rej_uniform_terminates(mld_shake128_stream 34 (M j))) ==>
     (mldsa_rv32_uniform_active M i <=> i<mldsa_rv32_uniform_rounds M)`;;

let MLDSA_UNIFORM_ACTIVE_ROUNDS = assume_spec MLDSA_UNIFORM_ACTIVE_ROUNDS_STMT;;

let MLDSA_UNIFORM_ROUNDS_RESULT_STMT =
 `!M j. (!q. q<4 ==> mld_rej_uniform_terminates(mld_shake128_stream 34 (M q))) /\ j<4 ==>
      mldsa_rv32_uniform_words (M j) (mldsa_rv32_uniform_rounds M)=list_of_seq (mld_poly_uniform(M j)) 256`;;

let MLDSA_UNIFORM_ROUNDS_RESULT = assume_spec MLDSA_UNIFORM_ROUNDS_RESULT_STMT;;

(* Only the sampler's data-dependent termination is assumed. The round
   count is a natural number and need not fit an RV32 register. *)
let MLDSA_UNIFORM_4X_REFILL_LOOP  = assuming_proofs (fun () ->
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
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;
