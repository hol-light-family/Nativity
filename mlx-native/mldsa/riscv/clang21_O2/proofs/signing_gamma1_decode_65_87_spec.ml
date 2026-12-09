(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let mldsa_signing_decode19_events = new_definition
 `mldsa_signing_decode19_events head branch indexed (d:int32) a pc i =
    CONS (EventJump(word(pc+branch),word(if i+1<128 then pc+head else pc+(branch+4)),(i+1<128)))
      (APPEND [EventStore(word_add d (word(8*i+4)),4);EventStore(word_add d (word(8*i)),4)]
              (MAP (\j. EventLoad(word_add a (word(5*i+j)),1))
                   (if indexed then [4;3;2;1;0] else [4;3;2;0;1])))`;;

(* A loop iteration consumes five bytes and writes two signed
   coefficients. The last x4 lane indexes its input relative to the
   first lane's buffer, while the other lanes advance an input pointer. *)
let mldsa_signing_decode19 name head bias indexed =
  let n=mk_small_numeral and steps=if indexed then 23 else 22 in
  let finish=head+4*steps in
  let ip ofs=vsubst[n ofs,`ofs:num`] `pc+ofs` in
  let regs=if indexed then
    `\i a d s. read A1 s = word_add d (word 1028) /\ read A2 s = word_sub a (word 2112) /\
               read A3 s = (word(2114+5*i):int32) /\ read A4 s = word 524288`
   else vsubst[n bias,`bias:num`]
    `\i a d s. read A1 s = word_add a (word(5*i+bias)) /\ read A2 s = word_add d (word 1028) /\ read A3 s = word 524288` in
  let at tm=rhs(concl(DEPTH_CONV BETA_CONV(vsubst[n head,`head:num`;n finish,`finish:num`;n(finish-4),`branch:num`;
    (if indexed then `T` else `F`),`indexed:bool`;regs,`regs:num->int32->int32->riscvstate->bool`] tm))) in
  let exec=MLDSA_SIGNING_EXEC name (head,finish) in
  let evs=at `mldsa_signing_decode19_events head branch indexed d a pc` in
  let bounds=prove(at `!k d a pc. k<=128 ==> memaccess_inbounds
      (ENUMERATEL k (mldsa_signing_decode19_events head branch indexed d a pc)) [a,640;d,1024] [d,1024]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[mldsa_signing_decode19_events;MAP;APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let next=prove(`!d:int32 i. i<128 ==>
   (~(word_add (word_add d (word(8*i+4))) (word 8)=word_add d (word 1028)) <=> i+1<128)`,
   REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
   CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<128 ==> (8*i+4)+8<4294967296`] THEN ASM_ARITH_TAC) in
  let addr p stride center j =
    let delta=j-center in
    let inst=vsubst[p,`p:int32`;n stride,`stride:num`;n center,`center:num`;n j,`j:num`;
                    n(if delta<0 then 4294967296+delta else delta),`offset:num`] in
    let lhs=inst `word_add (word_add p (word(stride*i+center))) (word offset):int32` in
    let rhs=inst `word_add p (word(stride*i+j)):int32` in
    let neg=if delta<0 then [GSYM(WORD_REDUCE_CONV(mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(-delta)))))] else [] in
    let eq t=prove(mk_eq(t,rhs),REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [eq lhs;eq(inst `word_add p (word((stride*i+center)+offset)):int32`)] in
  let indexedaddr=WORD_RULE `word_add (word_sub a (word 2112)) (word(2114+5*i)):int32 = word_add a (word(5*i+2))` in
  let addresses=map(REWRITE_RULE[ADD_CLAUSES])
    (flat(map(addr `a:int32` 5 bias)(0--4) @ map(addr `d:int32` 8 4)[0;4])) in
  let inst j tm=vsubst[n j,`j:num`] tm in
  prove(at `!d a pc. aligned 4 d /\ nonoverlapping (d,1024) (a,640) /\ nonoverlapping (d,1024) (word pc,libmldsa_size)
    ==> ?delta. !e x. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+head) /\ read A0 s=word_add d (word 4) /\ regs 0 a d s /\
           (!j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s=x j) /\ read events s=e)
      (\s. read PC s=word(pc+finish) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s=mld_polyz_unpack_19 x j) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta [a,640;d,1024] [d,1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,1024)])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC(list_mk_icomb "ENUMERATEL" [`128`;evs]) THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   ENSURES_WHILE_UP2_TAC `128` (ip head) (ip finish)
    (at `\i s. read A0 s=word_add d (word(8*i+4)) /\ regs i a d s /\
              (!j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s=x j) /\
              (!j. j<2*i ==> read(memory :> bytes32(word_add d (word(4*j)))) s=mld_polyz_unpack_19 x j) /\
              read events s=APPEND (ENUMERATEL i (mldsa_signing_decode19_events head branch indexed d a pc)) e`) THEN
   REPEAT CONJ_TAC THENL
    [ARITH_TAC;
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;LT;ENUMERATEL;APPEND];
     X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
     MAP_EVERY(fun j->SUBGOAL_THEN (inst j `read(memory :> bytes8(word_add a (word(5*i+j)))) s0=(x:num->byte)(5*i+j)`) ASSUME_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE(inst j `i<128 ==> 5*i+j<640`)];ALL_TAC]) (0--4) THEN
     SUBGOAL_THEN `aligned 4 (word_add d (word(8*i)):int32) /\ aligned 4 (word_add d (word(8*i+4)):int32)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
     RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
     MAP_EVERY(fun j->RV32_IMAGE_STEPS_TAC exec [j] THEN
       RULE_ASSUM_TAC(REWRITE_RULE(indexedaddr::addresses)) THEN ASM_REWRITE_TAC[]) (1--steps) THEN
     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[next] THEN REPEAT CONJ_TAC THEN
     TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
     TRY(REWRITE_TAC[ENUMERATEL_ADD1;mldsa_signing_decode19_events;MAP;APPEND;GSYM APPEND_ASSOC;ADD_CLAUSES] THEN
         CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
     GEN_REWRITE_TAC I [MLDSA_SIGNING_UNPACK2_PREFIX] THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[mld_polyz_unpack_19;ARITH_RULE `(2*i) DIV 2=i`;MOD_MULT;ARITH_RULE `(2*i+1) DIV 2=i`;MOD_MULT_ADD;ARITH;
                 LET_DEF;LET_END_DEF;ARITH_RULE `4*(2*i)=8*i`;ARITH_RULE `4*(2*i+1)=8*i+4`] THEN
     CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
     W(fun (_,w)->let xs=setify(find_terms(fun t->is_comb t && rator t=`x:num->byte`) w) in
       let vs=map(fun t->genvar(type_of t)) xs in ACCEPT_TAC(INST(zip xs vs)(BITBLAST_RULE(subst(zip vs xs) w))));
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC bounds THEN ARITH_TAC]);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_DECODE  = assuming_proofs (fun () ->
  mldsa_signing_decode19 "sign_gamma1_decode_scalar_65" 0xccc8 2 false);;

let mldsa_signing_gamma1_decode4 level heads =
  map2 (fun lane head -> mldsa_signing_decode19
    ("sign_gamma1_decode_" ^ string_of_int level ^ "_" ^ string_of_int lane)
    head (if lane=0 || lane=3 then 2 else 4) (lane=3)) (0--3) heads;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_DECODE  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_decode4 65 [0xcf58;0xcfc0;0xd02c;0xd0a0]);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_DECODE  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_decode4 87 [0x11304;0x1136c;0x113d8;0x1144c]);;
