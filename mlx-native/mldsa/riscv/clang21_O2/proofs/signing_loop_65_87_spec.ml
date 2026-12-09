(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_44_spec.ml";;

let rv32_mldsa_wide_retry_frame = new_definition
 `rv32_mldsa_wide_retry_frame l =
     MAYCHANGE [PC;A0;A1;if l=5 then S3 else S11;if l=5 then S7 else S6] ,, MAYCHANGE [events]`;;

let rv32_mldsa_wide_loop_local = new_definition
 `rv32_mldsa_wide_loop_local l pc sp n s <=>
    aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
    read SP s=sp /\ (l=5 ==> read(memory :> bytes32(word_add sp (word 24))) s=word 13105) /\
    read (if l=5 then S3 else S11) s=word n`;;

let rv32_mldsa_wide_loop_head = new_definition
 `rv32_mldsa_wide_loop_head l pc sp n e s <=>
    rv32_mldsa_wide_loop_local l pc sp n s /\
    read PC s=word(pc+(if l=5 then 0xe9e4 else 0x13308)) /\ read events s=e`;;

let rv32_mldsa_wide_loop_test = new_definition
 `rv32_mldsa_wide_loop_test l pc sp n reject e s <=>
    rv32_mldsa_wide_loop_local l pc sp n s /\
    read PC s=word(pc+(if l=5 then 0xef4c else 0x13870)) /\
    read (if l=5 then S7 else S6) s=(if reject then word 0xffffffff else word 0) /\ read events s=e`;;

let rv32_mldsa_wide_loop_exit = new_definition
 `rv32_mldsa_wide_loop_exit l pc sp exhausted e s <=>
    aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\ read SP s=sp /\
    read PC s=word(pc+((if l=5 then 0xef4c else 0x13870)+(if exhausted then 40 else 64))) /\
    read (if l=5 then S7 else S6) s=(if exhausted then word 0xfffffffc else word 0) /\ read events s=e`;;

let rv32_mldsa_wide_decision_events = new_definition
 `rv32_mldsa_wide_decision_events l pc sp n reject =
    let entry=if l=5 then 0xef4c else 0x13870 in
    let head=if l=5 then 0xe9e4 else 0x13308 in
    let j = \i t b. EventJump(word(pc+i):int32,word(pc+t),b) in
    if reject then APPEND
       (if n+1<mld_max_signing_attempts l then [j (entry+24) head T]
        else [j (entry+32) (entry+40) T;j (entry+24) (entry+28) F])
       (APPEND (if l=5 then [EventLoad(word_add sp (word 24),4)] else [])
               [j (entry+4) (entry+8) F])
    else [j (entry+36) (entry+64) T;j (entry+4) (entry+36) T]`;;

let mldsa_sign_wide_decision l entry branch =
  let at=vsubst[mk_small_numeral l,`l:num`] in
  let exec=MLDSA_SIGNING_EXEC ("sign_retry_framed_"^string_of_int l) (entry,entry+4) in
  prove(at `!pc sp n reject e J.
    n<mld_max_signing_attempts l /\ aligned 16 sp /\
    (!s s'. J s /\ rv32_mldsa_wide_retry_frame l s s' ==> J s') ==>
    ensures riscv
      (\s. rv32_mldsa_wide_loop_test l pc sp n reject e s /\ J s)
      (\s. (let tail=APPEND (rv32_mldsa_wide_decision_events l pc sp n reject) e in
            if reject /\ n+1<mld_max_signing_attempts l then rv32_mldsa_wide_loop_head l pc sp (n+1) tail s
            else rv32_mldsa_wide_loop_exit l pc sp reject tail s) /\ J s)
      (rv32_mldsa_wide_retry_frame l)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[rv32_mldsa_wide_loop_test;rv32_mldsa_wide_loop_head;rv32_mldsa_wide_loop_exit;
    rv32_mldsa_wide_loop_local;rv32_mldsa_wide_decision_events;rv32_mldsa_wide_retry_frame;LET_DEF;LET_END_DEF;ARITH] THEN
   ASM_CASES_TAC `reject:bool` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC (at `n+1<mld_max_signing_attempts l`) THEN ASM_REWRITE_TAC[ARITH] THEN
   ENSURES_INIT_TAC "s0" THEN MP_TAC(SPECL[`pc:num`;`n:num`;`reject:bool`;`e:(32 address_uarch_event)list`;`sp:int32`] branch) THEN
   ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let MLDSA_SIGN65_DECISION  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision 5 0xef4c MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION);;

let MLDSA_SIGN87_DECISION  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision 7 0x13870 MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION);;

let mldsa_sign_wide_bounded_loop l decision =
  let at=vsubst[mk_small_numeral l,`l:num`] in
  prove (at `!pc sp last reject body history J C.
    aligned 16 (sp:int32) /\ last < mld_max_signing_attempts l /\
    (!i. i < last ==> reject i) /\
    (reject last ==> SUC last = mld_max_signing_attempts l) /\
    C ,, C = C /\ (rv32_mldsa_wide_retry_frame l) subsumed C /\
    (!i s s'. J (SUC i) s /\ (rv32_mldsa_wide_retry_frame l) s s' ==> J (SUC i) s') /\
    (!i. history(SUC i) = APPEND (rv32_mldsa_wide_decision_events l pc sp i (reject i))
                                  (APPEND (body i) (history i))) /\
    (!i. i <= last
         ==> ensures riscv (\s. rv32_mldsa_wide_loop_head l pc sp i (history i) s /\ J i s)
                          (\s. rv32_mldsa_wide_loop_test l pc sp i (reject i)
                                 (APPEND (body i) (history i)) s /\ J (SUC i) s) C)
    ==> ensures riscv
         (\s. rv32_mldsa_wide_loop_head l pc sp 0 (history 0) s /\ J 0 s)
         (\s. rv32_mldsa_wide_loop_exit l pc sp (reject last) (history(SUC last)) s /\ J (SUC last) s) C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MLDSA_SIGN44_CHAIN THEN
  MAP_EVERY EXISTS_TAC
    [`last:num`;
     (at `\i s. rv32_mldsa_wide_loop_test l pc sp i (reject i) (APPEND (body i) (history i)) s /\ J (SUC i) s`)] THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`;`sp:int32`;`i:num`;`(reject:num->bool) i`;
       `APPEND (body (i:num)) (history i):(32 address_uarch_event)list`;`(J:num->riscvstate->bool) (SUC i)`]
      decision) THEN
    SUBGOAL_THEN (at `i < mld_max_signing_attempts l /\ i+1 < mld_max_signing_attempts l`)
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF;ADD1];
    MP_TAC(SPECL [`pc:num`;`sp:int32`;`last:num`;`(reject:num->bool) last`;
      `APPEND (body (last:num)) (history last):(32 address_uarch_event)list`;`(J:num->riscvstate->bool) (SUC last)`]
      decision) THEN
    SUBGOAL_THEN (at `~(reject last /\ last+1 < mld_max_signing_attempts l)`) ASSUME_TAC THENL
     [ASM_CASES_TAC `(reject:num->bool) last` THEN ASM_SIMP_TAC[GSYM ADD1;LT_REFL];ALL_TAC] THEN
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF]] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC (at `rv32_mldsa_wide_retry_frame l`) THEN ASM_REWRITE_TAC[]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_BOUNDED_LOOP  = assuming_proofs (fun () ->
  mldsa_sign_wide_bounded_loop 5 MLDSA_SIGN65_DECISION);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_BOUNDED_LOOP  = assuming_proofs (fun () ->
  mldsa_sign_wide_bounded_loop 7 MLDSA_SIGN87_DECISION);;
