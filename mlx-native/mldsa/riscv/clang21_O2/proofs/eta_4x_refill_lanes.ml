(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_pass_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_stream_spec.ml";;

(* The first lane reloads the later destination, flag and source registers
   even when it skips its scan. Off=256 takes the skip, writes no output
   bytes and consumes no further declassified bits from that lane. *)
let mldsa_rv32_eta_optional_lane level eta lane entry head skipentry exit pass =
  let num=mk_small_numeral and short=eta=2 and s=`s:riscvstate` in
  let stride=if short then 160 else 288 in let extent=1216+3*stride+136 in
  let src j=vsubst[num(1216+stride*j),`k:num`] `word_add sp (word k):int32` in
  let a=`a:int32` and flag=`word(bitval(off<256)):int32` in
  let ptr j=mk_var("p"^string_of_int j,`:int32`) and fl j=mk_var("f"^string_of_int j,`:int32`) in
  let ctr=el lane [`S8`;`S9`;`S10`;`S11`] in
  let rr r v=mk_eq(list_mk_icomb "read" [r;s],v) in
  let slot k v=mk_eq(vsubst[num k,`k:num`] `read(memory :> bytes32(word_add sp (word k))) (s:riscvstate)`,v) in
  let sources=if short then [`A6`;`A7`;`T0`] else [`A6`;`A7`;`A3`] in
  let selectors=if short then [`S4`;`T4`;`T2`] else [`S4`;`T4`;`S3`] in
  let outputs=if short then [`T5`;`T3`;`S2`;`A5`] else [`T5`;`T3`;`A5`;`A4`] in
  let fixed=map (fun(r,n)->rr r (mk_icomb(`word:num->int32`,num n))) (if short then
    [`S6`,15;`S7`,255;`S5`,205;`S1`,135] else [`S6`,8;`S7`,4;`S5`,143;`S1`,255;`S2`,135]) in
  let extra,post,args=if lane=0 then
    (if short then [slot 12 a;slot 16 (ptr 1);rr `S3` (ptr 2);rr `S2` (fl 2)]
     else [slot 8 a;slot 12 (ptr 1);slot 16 (ptr 2)]) @ [rr `S4` flag;slot 20 (ptr 3);slot 28 (fl 1)],
    map2 rr sources (map src [1;2;3]) @ map2 rr (tl outputs) (map ptr [1;2;3]) @
      [rr `T4` (fl 1)] @ (if short then [rr `T2` (fl 2)] else []),
    map ptr [1;2;3] @ [fl 1] @ (if short then [fl 2] else [])
    else [rr (el (lane-1) sources) (src lane);rr (el lane outputs) a;
          (if lane=3 then slot 24 flag else rr (el lane selectors) flag)],[],[] in
  let temps=(if short then [`A0`;`A1`;`A2`;`A3`;`A4`] else [`A0`;`A1`;`A2`;(if lane=3 then `A5` else `T0`)]) @
    (if lane=0 then (if short then [`A5`;`A6`;`A7`;`T0`;`T1`;`T2`;`T3`;`T4`;`T5`;`S2`]
      else [`A3`;`A4`;`A5`;`A6`;`A7`;`T1`;`T3`;`T4`;`T5`]) else []) in
  let bind=vsubst[num eta,`eta:num`;num entry,`entry:num`;num exit,`exit:num`;num extent,`extent:num`;
    src lane,`src:int32`;ctr,`ctr:(riscvstate,int32)component`;mk_abs(s,list_mk_conj(fixed@extra)),`live:riscvstate->bool`;
    mk_abs(s,if post=[] then `T` else list_mk_conj post),`next:riscvstate->bool`;
    mk_list(setify(`PC`::ctr::temps),`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let pre=bind `aligned 4 (word pc:int32) /\ aligned 4 (sp:int32) /\ aligned 4 (a:int32) /\ off<=256 /\
     nonoverlapping (a,1024) (word pc,libmldsa_size) /\ nonoverlapping (a,1024) (sp,extent)` in
  let run=bind `mld_rej_eta_declass eta 256 off (mldsa_rv32_buffer_byte B) 136=D ==>
   ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read ctr s=(word off:int32) /\ live s /\
         read(memory :> bytes(src,136)) s=B /\ read events s=e)
    (\s. let ws=mldsa_rv32_eta_words eta off (mldsa_rv32_buffer_byte B) (2*(LENGTH D DIV 2)) in
         read PC s=word(pc+exit) /\ next s /\ read ctr s=(word(mldsa_rv32_eta_count off D (LENGTH D DIV 2)):int32) /\
         read(memory :> bytes(word_add a (word(4*off)),4*LENGTH ws)) s=num_of_wordlist ws /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [sp,extent] [word_add a (word(4*off)),4*(256-off)])
    (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add a (word(4*off)),4*(256-off))])` in
  let stmt=list_mk_forall([`pc:num`;`sp:int32`;a;`off:num`;`D:bool list`],mk_imp(pre,mk_exists(`delta:(32 address_uarch_event)list`,
    list_mk_forall(`B:num`::`e:(32 address_uarch_event)list`::args,run)))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open optional eta lane" in
  let exec=MLDSA_SIGNING_EXEC ("eta_refill_lane_"^string_of_int level^"_"^string_of_int lane) (entry,exit) in
  let guard=if lane=3 then 3 else 2 and n=(head-entry)/4 in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;WORD_SUB_0;ADD_CLAUSES] in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `off<256` THENL
   [X_META_EXISTS_TAC `processed:(32 address_uarch_event)list`;X_META_EXISTS_TAC `skipped:(32 address_uarch_event)list`] THEN
   REPEAT GEN_TAC THEN DISCH_TAC THEN LABEL_TAC "pass" pass THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP(SPECL[num eta;`off:num`;`mldsa_rv32_buffer_byte B`;`136`;`D:bool list`] MLDSA_ETA_COUNTER_FROM_BITS)) THEN
   ASM_REWRITE_TAC[BITVAL_CLAUSES;LET_DEF;LET_END_DEF] THENL
   [ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--n) THEN
    MLDSA_SIGNING_CALL_TAC ~simps:ar exec "pass" [`pc:num`;`read events s`;a;src lane;`B:num`;`off:num`] (n+1);
    SUBGOAL_THEN `off=256` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--(guard+(exit-skipentry)/4))] THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[prove(`!D i. mldsa_rv32_eta_count 256 D i=256`,REWRITE_TAC[mldsa_rv32_eta_count] THEN ARITH_TAC);
     prove(`!eta b n. mldsa_rv32_eta_words eta 256 b n=[]`,REWRITE_TAC[mldsa_rv32_eta_words;SUB_REFL;SUB_LIST_CLAUSES]);
     LENGTH;MULT_CLAUSES;CONJUNCT1 num_of_wordlist;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] THEN
   ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN (CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
