(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_SIGN_HINT_SMALL_EQ_STMT =
 `!n m. n<4294967296 /\ m<4294967296 ==> ((word n:int32)=word m <=> n=m)`;;

let MLDSA_SIGN_HINT_SMALL_EQ = assume_spec MLDSA_SIGN_HINT_SMALL_EQ_STMT;;

(* With a hint present, the 81st index branches directly to the error
   epilogue. Each earlier index occupies precisely one byte. *)
let mldsa_sign44_hint_count row =
  let test,inc=el row [0x6ac0,0x6a8c;0x6b10,0x6b20;0x6bc8,0x6b94;0x6c48,0x6c14] in
  let jump=row<>1 and n=mk_small_numeral in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_count_"^string_of_int row) (test,test+(if jump then 20 else 16)) in
  let at=vsubst[n test,`test:num`;n inc,`inc:num`;(if row mod 2=0 then `A4` else `A5`),`limit:(riscvstate,int32)component`;
    (if row=3 then `A6` else `A7`),`tmp:(riscvstate,int32)component`] in
  let trace=at(vsubst[n(test+16),`last:num`;n(test+4),`body:num`;(if jump then `T` else `F`),`jump:bool`]
     `if cnt=80 then [EventJump(word(pc+test),word(pc+0x6c5c),T)] else
       APPEND (if jump then [EventJump(word(pc+last),word(pc+inc),T)] else [])
              [EventStore(word_add d (word cnt),1);EventJump(word(pc+test),word(pc+body),F)] :(32 address_uarch_event)list`) in
  prove(at `!pc d i cnt. i<256 /\ cnt<=80 /\ nonoverlapping (d:int32,80) (word pc,libmldsa_size) ==>
    ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+test) /\ read S1 s=d /\ read S6 s=word cnt /\ read A0 s=word i /\
         read limit s=(word 80:int32) /\ read events s=e)
    (\s. read PC s=word(if cnt=80 then pc+0x6c5c else pc+inc) /\ read S6 s=word(if cnt=80 then 80 else cnt+1) /\
         (cnt<80 ==> read(memory :> bytes8(word_add d (word cnt))) s=word i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [d,80] [d,80])
    (MAYCHANGE [PC;S6;tmp] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add d (word cnt),if cnt=80 then 0 else 1)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(word cnt:int32=word 80) <=> cnt=80` ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGN_HINT_SMALL_EQ THEN ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC trace THEN ASM_CASES_TAC `cnt=80` THENL
     [ASM_REWRITE_TAC[LT_REFL;APPEND] THEN GEN_TAC THEN
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      SUBGOAL_THEN `cnt<80` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
      FIRST_ASSUM(fun th->if concl th=`~(cnt=80)` then
        SUBGOAL_THEN `~(word cnt:int32=word 80)` (fun h->RULE_ASSUM_TAC(REWRITE_RULE[h])) else NO_TAC) THENL
       [ASM_REWRITE_TAC[];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (2--(if jump then 5 else 4)) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[GSYM WORD_ADD;WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH;GSYM WORD_ADD_ASSOC] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<256 ==> i<4294967296`;APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

(* After a skipped or stored hint the loop advances both inputs. The
   fourth row uses the saved register S0 for the unpacked high words. *)
let mldsa_sign44_hint_next row =
  let inc,head,exit=el row [0x6a8c,0x6a9c,0x6ad4;0x6b20,0x6b30,0x6b58;
                             0x6b94,0x6ba4,0x6bdc;0x6c14,0x6c24,0x6c8c] in
  let odd=row mod 2=1 and n=mk_small_numeral in
  let lo,hi,bound=if odd then `A1`,(if row=3 then `S0` else `A6`),`A2` else `A5`,`A6`,`A1` in
  let at=vsubst[n inc,`inc:num`;n head,`head:num`;n exit,`exit:num`;lo,`lo:(riscvstate,int32)component`;
    hi,`hi:(riscvstate,int32)component`;bound,`bound:(riscvstate,int32)component`] in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_next_"^string_of_int row) (inc,inc+16) in
  prove(at `!pc a b i. i<256 ==> ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+inc) /\ read lo s=(a:int32) /\ read hi s=(b:int32) /\
         read A0 s=word i /\ read bound s=(word 256:int32) /\ read events s=e)
    (\s. read PC s=word(if i+1=256 then pc+exit else pc+head) /\ read A0 s=word(i+1) /\
         read lo s=word_add a (word 4) /\ read hi s=word_add b (word 4) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [] [])
    (MAYCHANGE [PC;A0;lo;hi] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(word(i+1):int32=word 256) <=> i+1=256` ASSUME_TAC THENL
      [MATCH_MP_TAC MLDSA_SIGN_HINT_SMALL_EQ THEN ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC (at(vsubst[n(inc+12),`branch:num`]
      `[EventJump(word(pc+branch),word(if i+1=256 then pc+exit else pc+head),(i+1=256))] :(32 address_uarch_event)list`)) THEN
    ASM_CASES_TAC `i+1=256` THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
    REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_COUNT  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_count (0--3));;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_NEXT  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_next (0--3));;
