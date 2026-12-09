(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_65_spec.ml";;

let mldsa_signing_w1_32_pack_iter = new_definition
 `mldsa_signing_w1_32_pack_iter (d:int32) a pc i =
   [EventJump(word(pc+0x7d54),word(if i+1<128 then pc+0x7d38 else pc+0x7d58),(i+1<128));
    EventStore(word_add d (word i),1);EventLoad(word_add a (word(8*i)),4);
    EventLoad(word_add a (word(8*i+4)),4)]`;;

let mldsa_signing_w1_32_unpack_iter = new_definition
 `mldsa_signing_w1_32_unpack_iter (d:int32) a pc i =
   [EventJump(word(pc+0x7df0),word(if i+1<128 then pc+0x7dd0 else pc+0x7df4),(i+1<128));
    EventStore(word_add d (word(8*i+4)),4);EventLoad(word_add a (word i),1);
    EventStore(word_add d (word(8*i)),4);EventLoad(word_add a (word i),1)]`;;

let mldsa_signing_w1_32 pack =
  let n=mk_small_numeral in
  let entry,ret,events,model,dc,sa,sd = if pack then
    layout "mldsa_polyw1_pack_32",0x7d58,mldsa_signing_w1_32_pack_iter,mld_polyw1_pack_32,
      128,1024,128
    else layout "mldsa_polyw1_unpack_32",0x7df4,mldsa_signing_w1_32_unpack_iter,
      mld_polyw1_unpack_32,256,128,1024 in
  let exec=MLDSA_SIGNING_EXEC (if pack then "sign_w1_pack_32" else "sign_w1_unpack_32") (entry,ret+4) in
  let p=if pack then `a:int32` else `d:int32` and b=if pack then `d:int32` else `a:int32` in
  let src=if pack then `!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=(x:num->int32) j`
          else `!j. j<128 ==> read(memory :> bytes8(word_add a (word j))) s=(x:num->byte) j` in
  let dest=if pack then `\j. read(memory :> bytes8(word_add d (word j))) s=mld_polyw1_pack_32 x j`
           else `\j. read(memory :> bytes32(word_add d (word(4*j)))) s=mld_polyw1_unpack_32 x j` in
  let mkpre t=rhs(concl(DEPTH_CONV BETA_CONV(vsubst[mk_abs(`s:riscvstate`,src),`src:riscvstate->bool`;
    mk_abs(`s:riscvstate`,dest),`dst:riscvstate->num->bool`;n entry,`entry:num`;n ret,`ret:num`;n sa,`sa:num`;n sd,`sd:num`;
    n dc,`count:num`;p,`p:int32`;b,`b:int32`;
    fst(strip_comb(lhs(concl(SPEC_ALL events)))),`iter:int32->int32->num->num->(32 address_uarch_event)list`] t))) in
  let stmt=mkpre `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 (p:int32) /\ aligned 4 ra /\
      nonoverlapping (d,sd) (a,sa) /\ nonoverlapping (d,sd) (word pc,libmldsa_size) ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s=word(pc+entry) /\ read RA s=ra /\ C_ARGUMENTS [d;a] s /\ src s /\ read events s=e)
       (\s. read PC s=ra /\ (!j. j<count ==> dst s j) /\ read events s=APPEND (trace d a pc ra) e /\
            memaccess_inbounds (trace d a pc ra) [a,sa;d,sd] [d,sd])
       (MAYCHANGE [PC;A0;A1;A2;A3;A4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,sd)])` in
  let trace=`trace:int32->int32->num->int32->(32 address_uarch_event)list` in
  let x = find (fun t->name_of t="x") (frees stmt) in
  let bind=[`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;x;`pc:num`;`ra:int32`;`cp:num`;`ms:num`;`rb:num`] in
  let counter=if pack then `A0` else `A1` and words=if pack then `A1` else `A0` in
  let inv=mkpre(vsubst[counter,`counter:(riscvstate,int32)component`;words,`words:(riscvstate,int32)component`;n(dc/128),`lanes:num`]
    `\i s. read RA s=ra /\ read counter s=word_add b (word i) /\ read words s=word_add (p:int32) (word(8*i+4)) /\
      read A2 s=word_add b (word 128) /\ src s /\ (!j. j<lanes*i ==> dst s j) /\
      read events s=APPEND (ENUMERATEL i (iter (d:int32) (a:int32) (pc:num))) e`) in
  let bounds=prove(mkpre `!k (d:int32) (a:int32) (pc:num). k<=128 ==> memaccess_inbounds (ENUMERATEL k (iter (d:int32) (a:int32) (pc:num))) [a,sa;d,sd] [d,sd]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let address=prove(`word_add (word_add p (word(8*i+4))) (word 4294967292):int32 = word_add p (word(8*i))`,
    REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV `word_neg(word 4):int32`)] THEN CONV_TAC WORD_RULE) in
  let index=[ARITH_RULE `4*(2*i+1)=8*i+4`;ARITH_RULE `4*(2*i)=8*i`] in
  prove(mk_exists(trace,list_mk_forall(bind,stmt)),
    EXISTS_TAC (mkpre `\(d:int32) (a:int32) pc (ra:int32). CONS (EventJump(word(pc+ret),ra:int32,T)) (ENUMERATEL 128 (iter (d:int32) (a:int32) (pc:num)))`) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    W(fun (_,g)->let s,pre=dest_abs(el 1(snd(strip_comb g))) in
      MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`,rand pre)))
        ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC `128` (mkpre `pc+entry+8` |> fun t->rhs(concl(NUM_REDUCE_CONV t))) (mkpre `pc+ret`) inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY(fun j->let at=vsubst[p,`p:int32`;n j,`k:num`] in
        SUBGOAL_THEN(at `aligned 4 (word_add p (word(8*i+k)):int32)`) ASSUME_TAC THENL
         [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC]) [0;4] THEN
      (if pack then MAP_EVERY (fun j->let at=vsubst[n j,`k:num`] in
         SUBGOAL_THEN (at `read(memory :> bytes32(word_add a (word(4*(2*i+k))))) s0=(x:num->int32)(2*i+k)`) ASSUME_TAC THENL
          [ASM_SIMP_TAC[ARITH_RULE(at `i<128 ==> 2*i+k<256`)];ALL_TAC]) [0;1]
       else SUBGOAL_THEN `read(memory :> bytes8(word_add a (word i))) s0=(x:num->byte) i` ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::index)) THEN
      MAP_EVERY(fun j->RV32_IMAGE_STEPS_TAC exec [j] THEN RULE_ASSUM_TAC(REWRITE_RULE[address])) (1--((ret-entry-8)/4)) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_SIGNING_UNPACK_ETA4_BRANCH] THEN
      REPEAT CONJ_TAC THEN TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY(REWRITE_TAC[ENUMERATEL_ADD1;events;APPEND;GSYM APPEND_ASSOC] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      (if pack then REWRITE_TAC[MULT_CLAUSES;ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p\/q ==> r) <=> (p ==> r)/\(q ==> r)`;FORALL_AND_THM;FORALL_UNWIND_THM2]
       else GEN_REWRITE_TAC I [MLDSA_SIGNING_UNPACK2_PREFIX]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES;model;LET_DEF;LET_END_DEF]) THEN ASM_REWRITE_TAC(index@[model;LET_DEF;LET_END_DEF;ARITH_RULE `(2*i) DIV 2=i`;ARITH_RULE `(2*i+1) DIV 2=i`;MOD_MULT;MOD_MULT_ADD]) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN TRY(AP_TERM_TAC THEN MATCH_ACCEPT_TAC WORD_OR_SYM);
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES] o CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
      CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC bounds THEN ARITH_TAC]]);;

let MLDSA_NATIVE_POLYW1_PACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_w1_32 true);;

let MLDSA_NATIVE_POLYW1_UNPACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_w1_32 false);;
