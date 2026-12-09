(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_count_44_spec.ml";;

(* Store the coefficient index until omega hints have been recorded. *)
let mldsa_signing_hint_count name test inc failure omega =
  let n=mk_small_numeral in
  let exec=MLDSA_SIGNING_EXEC name (test,test+20) in
  let at=vsubst[n test,`test:num`;n inc,`inc:num`;n failure,`failure:num`;n omega,`cap:num`] in
  let trace=at(vsubst[n(test+16),`last:num`;n(test+4),`body:num`]
     `if cnt=cap then [EventJump(word(pc+test),word(pc+failure),T)] else
       APPEND [EventJump(word(pc+last),word(pc+inc),T)]
              [EventStore(word_add d (word cnt),1);EventJump(word(pc+test),word(pc+body),F)] :(32 address_uarch_event)list`) in
  prove(at `!pc d i cnt. i<256 /\ cnt<=cap /\ nonoverlapping (d:int32,cap) (word pc,libmldsa_size) ==>
    ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+test) /\ read S3 s=d /\ read S5 s=word cnt /\ read A0 s=word i /\
         read S8 s=(word cap:int32) /\ read events s=e)
    (\s. read PC s=word(if cnt=cap then pc+failure else pc+inc) /\ read S5 s=word(if cnt=cap then cap else cnt+1) /\
         (cnt<cap ==> read(memory :> bytes8(word_add d (word cnt))) s=word i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [d,cap] [d,cap])
    (MAYCHANGE [PC;S5;A3] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add d (word cnt),if cnt=cap then 0 else 1)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN (at `(word cnt:int32=word cap) <=> cnt=cap`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGN_HINT_SMALL_EQ THEN ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC trace THEN ASM_CASES_TAC (at `cnt:num=cap`) THENL
     [ASM_REWRITE_TAC[LT_REFL;APPEND] THEN GEN_TAC THEN
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      SUBGOAL_THEN (at `cnt<cap`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
      FIRST_ASSUM(fun th->if concl th=at `~(cnt:num=cap)` then
        SUBGOAL_THEN (at `~(word cnt:int32=word cap)`) (fun h->RULE_ASSUM_TAC(REWRITE_RULE[h])) else NO_TAC) THENL
       [ASM_REWRITE_TAC[];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (2--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD;WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH;GSYM WORD_ADD_ASSOC] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<256 ==> i<4294967296`;APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_signing_hint_next name inc head exit =
  let n=mk_small_numeral in
  let at=vsubst[n inc,`inc:num`;n head,`head:num`;n exit,`exit:num`] in
  let exec=MLDSA_SIGNING_EXEC name (inc,inc+16) in
  prove(at `!pc a b i. i<256 ==> ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+inc) /\ read A1 s=(a:int32) /\ read A2 s=(b:int32) /\
         read A0 s=word i /\ read S7 s=(word 256:int32) /\ read events s=e)
    (\s. read PC s=word(if i+1=256 then pc+exit else pc+head) /\ read A0 s=word(i+1) /\
         read A1 s=word_add a (word 4) /\ read A2 s=word_add b (word 4) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [] [])
    (MAYCHANGE [PC;A0;A1;A2] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(word(i+1):int32=word 256) <=> i+1=256` ASSUME_TAC THENL
      [MATCH_MP_TAC MLDSA_SIGN_HINT_SMALL_EQ THEN ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC (at(vsubst[n(inc+12),`branch:num`]
      `[EventJump(word(pc+branch),word(if i+1=256 then pc+exit else pc+head),(i+1=256))] :(32 address_uarch_event)list`)) THEN
    ASM_CASES_TAC `i+1=256` THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
    REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_COUNT  = assuming_proofs (fun () ->
  mldsa_signing_hint_count "sign_hint_count_65" 0xc374 0xc340 0xc388 55);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_COUNT  = assuming_proofs (fun () ->
  mldsa_signing_hint_count "sign_hint_count_87" 0x107ac 0x10778 0x107c0 75);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_NEXT  = assuming_proofs (fun () ->
  mldsa_signing_hint_next "sign_hint_next_65" 0xc340 0xc350 0xc304);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_NEXT  = assuming_proofs (fun () ->
  mldsa_signing_hint_next "sign_hint_next_87" 0x10778 0x10788 0x1073c);;
