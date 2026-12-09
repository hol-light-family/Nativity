(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/lib/check_pk_compare.ml";;
needs "lib/riscv/event_bounds.ml";;

let RV32_DEC_BYTES_OF_DIGITS = prove
 (`!p:int32 k n s:riscvstate.
    n<2 EXP (8*k) /\ (!i. i<k ==> read(memory :> bytes8(word_add p (word i))) s =
                                  word((n DIV 2 EXP (8*i)) MOD 256)) ==>
    read(memory :> bytes(p,k)) s = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES8_ELEMENT;READ_ELEMENT;READ_BYTES] THEN
  STRIP_TAC THEN TRANS_TAC EQ_TRANS `nsum {i | i<k} (\i. 2 EXP (8*i)*limb 8 n i)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_8;limb;NUM_REDUCE_CONV `2 EXP 8`;MOD_MOD_REFL];
    MATCH_MP_TAC DIGITSUM_WORKS_LIMB THEN ASM_REWRITE_TAC[]]);;

let rv32_dec_select_events = new_definition
 `rv32_dec_select_events (d:int32) (a:int32) loop branch tail i =
   [EventJump(word branch,word(if i+1<32 then loop else tail),(i+1<32));
    EventStore(word_add d (word i),1);EventLoad(word_add a (word i),1);EventLoad(word_add d (word i),1)]`;;

let RV32_DEC_SELECT_INBOUNDS = prove
 (`!d a loop branch tail. memaccess_inbounds
      (ENUMERATEL 32 (rv32_dec_select_events d a loop branch tail)) [d,32;a,32] [d,32]`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rv32_dec_select_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let rv32_dec_select_rule segment exec start dstreg limitreg =
  let at = vsubst [segment,`segment:byte list`;dstreg,mk_var("dstreg",type_of dstreg);
                   limitreg,mk_var("limitreg",type_of limitreg);
                   mk_small_numeral start,`loop:num`;mk_small_numeral(start+40),`branch:num`;
                   mk_small_numeral(start+44),`finish:num`] in
  prove(at `!e d a x y keep pc.
    nonoverlapping (d,32) (a,32) /\ nonoverlapping (d,32) (word(pc+load1),load1_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
            read PC s = word(pc+loop) /\ read A0 s = (if keep then word 0xffffff01 else word 0) /\
            read dstreg s = d /\ read A1 s = a /\ read limitreg s = word_add a (word 32) /\
            read(memory :> bytes(d,32)) s = x /\ read(memory :> bytes(a,32)) s = y /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ read(memory :> bytes(d,32)) s = (if keep then x else y) /\
            read events s = APPEND (ENUMERATEL 32 (rv32_dec_select_events d a (pc+loop) (pc+branch) (pc+finish))) e)
       (MAYCHANGE [PC;dstreg;A1;A2;A3;A4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,32)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `32` (at `pc+loop:num`) (at `pc+finish:num`)
    (at `\i s. read dstreg s = word_add d (word i) /\ read A1 s = word_add a (word i) /\
      read limitreg s = word_add a (word 32) /\ read A0 s = (if keep then word 0xffffff01 else word 0) /\
      read(memory :> bytes(a,32)) s = y /\ x<2 EXP 256 /\ y<2 EXP 256 /\
      (!j. j<i ==> read(memory :> bytes8(word_add d (word j))) s = word(((if keep then x else y) DIV 2 EXP (8*j)) MOD 256)) /\
      (!j. i<=j /\ j<32 ==> read(memory :> bytes8(word_add d (word j))) s = word((x DIV 2 EXP (8*j)) MOD 256)) /\
      read events s = APPEND (ENUMERATEL i (rv32_dec_select_events d a (pc+loop) (pc+branch) (pc+finish))) e`) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LT; LE_0; WORD_ADD_0; ENUMERATEL;APPEND;READ_MEMORY_BYTES8_OF_NUM] THEN
      TRY (W(fun (_,w) -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check(fun th -> is_eq(concl th) && rhs(concl th) = lhand w))) THEN
           REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM (NUM_REDUCE_CONV `8*32`); READ_BYTES_BOUND] THEN NO_TAC) THEN
      TRY(UNDISCH_TAC `j < 0` THEN REWRITE_TAC[LT]) THEN SUBSUMED_ID_MAYCHANGE_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read(memory :> bytes8(word_add d (word i))) s0 = word((x DIV 2 EXP (8*i)) MOD 256) /\
                    (!j. i+1<=j /\ j<32 ==> read(memory :> bytes8(word_add d (word j))) s0 =
                                             word((x DIV 2 EXP (8*j)) MOD 256))`
        STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ALL_TAC;REPEAT STRIP_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      MP_TAC(SPECL [`a:int32`;`32`;`y:num`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RV32_IMAGE_STEPS_TAC exec (1--11) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CHECKPK_BRANCH;ARITH_RULE `32<2 EXP 32`] THEN
      CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[];ALL_TAC] THEN
      CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN CONJ_TAC THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN BITBLAST_TAC;
        REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;rv32_dec_select_events;APPEND] THEN COND_CASES_TAC THEN REWRITE_TAC[]];
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(MATCH_MP_TAC RV32_DEC_BYTES_OF_DIGITS THEN ASM_REWRITE_TAC[NUM_REDUCE_CONV `8*32`] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN SUBSUMED_ID_MAYCHANGE_TAC]);;
