(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_compare_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_pk_from_sk_cmp_events = new_definition
 `mldsa_pk_from_sk_cmp_events head len p q pc i =
    [EventJump(word(pc+(head+28)),word(pc+(if i+1<len then head else head+32)),(i+1<len));
     EventLoad(word_add q (word i):int32,1);EventLoad(word_add p (word i):int32,1)]`;;

let MLDSA_PK_FROM_SK_COMPARE_BOUNDS_STMT =
 `!m len head p q pc. m<=len ==>
    memaccess_inbounds (ENUMERATEL m (mldsa_pk_from_sk_cmp_events head len p q pc)) [p,len;q,len] []`;;

let MLDSA_PK_FROM_SK_COMPARE_BOUNDS = assume_spec MLDSA_PK_FROM_SK_COMPARE_BOUNDS_STMT;;

(* Both loops load p[i] then q[i]. The second pointer controls the
   backedge, and the other accumulator cancels in the caller's mask. *)
let mldsa_pk_from_sk_compare head len p_reg q_reg end_reg or_reg clobbers =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_cmp_"^string_of_int head) (head,head+32) in
  let at=vsubst[n head,`head:num`;n(head+32),`stop:num`;n len,`len:num`;
    p_reg,`rp:(riscvstate,int32)component`;q_reg,`rq:(riscvstate,int32)component`;end_reg,`limit:(riscvstate,int32)component`;
    or_reg,`acc:(riscvstate,int32)component`;mk_list(clobbers,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let inv=at `\i s:riscvstate.
    read rp s=word_add p (word i) /\ read rq s=word_add q (word i) /\ read limit s=word_add q (word len) /\
    read (acc:(riscvstate,int32)component) s=word_zx(mldsa_verify_diff x y i) /\
    (!j. j<len ==> read(memory :> bytes8(word_add p (word j))) s=x j) /\
    (!j. j<len ==> read(memory :> bytes8(word_add q (word j))) s=y j) /\
    read events s=APPEND (ENUMERATEL i (mldsa_pk_from_sk_cmp_events head len p q pc)) e` in
  prove(at `!e pc p q x y. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+head) /\ read rp s=p /\ read rq s=q /\ read limit s=word_add q (word len) /\ read (acc:(riscvstate,int32)component) s=word 0 /\
         (!j. j<len ==> read(memory :> bytes8(word_add p (word j))) s=x j) /\
         (!j. j<len ==> read(memory :> bytes8(word_add q (word j))) s=y j) /\ read events s=e)
    (\s. read PC s=word(pc+stop) /\ read (acc:(riscvstate,int32)component) s=word_zx(mldsa_verify_diff x y len) /\
         read events s=APPEND (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p q pc)) e /\
         memaccess_inbounds (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p q pc)) [p,len;q,len] [])
    (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN ENSURES_WHILE_UP2_TAC (n len) (at `pc+head`) (at `pc+stop`) inv THEN REPEAT CONJ_TAC THENL
    [ARITH_TAC;
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0;ENUMERATEL;APPEND;mldsa_verify_diff;WORD_ZX_0];
     X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
     SUBGOAL_THEN `read(memory :> bytes8(word_add p (word i))) s0=(x:num->byte) i /\
                   read(memory :> bytes8(word_add q (word i))) s0=(y:num->byte) i` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
     RV32_IMAGE_STEPS_TAC exec (1--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN(at `~(word_add (word_add q (word i)) (word 1):int32=word_add q (word len)) <=> i+1<len`)
       (fun th->REWRITE_TAC[th]) THENL
      [REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE(at `i<len ==> i+1<4294967296`)] THEN ASM_ARITH_TAC;ALL_TAC] THEN
     REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM WORD_ZX_XOR;GSYM WORD_ZX_OR;GSYM ADD1;mldsa_verify_diff;
       ENUMERATEL;mldsa_pk_from_sk_cmp_events;GSYM APPEND_ASSOC;APPEND] THEN REWRITE_TAC[ADD1] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
     ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLDSA_PK_FROM_SK_COMPARE_BOUNDS THEN ARITH_TAC]);;
