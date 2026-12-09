(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/lib/check_pk.ml";;

(* The ABI gives 16-byte alignment and the wrappers round their local SP
   down to 32. For either alignment, the callee stack is a subrange of
   the caller's complete frame, including padding. All addresses are RV32
   words, so the argument also applies to intervals crossing address zero. *)

let RV32_ZERO_SUBFRAME = prove
 (`!top:int32 gap n size.
    gap+n <= size /\ nonoverlapping (word 0,1) (word_sub top (word size),size)
    ==> nonoverlapping (word 0,1) (word_sub (word_sub top (word gap)) (word n),n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`i:num`;`size-(gap+n)+j`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE);;

let RV32_ZERO_ALIGNED_SUBFRAME = prove
 (`!sp:int32 frame depth total buf.
    aligned 16 sp /\ word_and sp (word 4294967264) = buf /\ depth <= total /\
    nonoverlapping (word 0,1)
      (word_sub (word_add sp (word frame)) (word(total+(frame+16))),total+(frame+16))
    ==> nonoverlapping (word 0,1) (word_sub buf (word depth),depth)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `buf:int32 = sp \/ buf = word_sub sp (word 16)`
   (DISJ_CASES_THEN SUBST1_TAC) THENL
   [MP_TAC(SPEC `word_sub sp (word 32):int32` CHECKPK2_BUFFER_ADDRESS) THEN
    ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int32 = x`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int32 = x`;
      WORD_RULE `word_add (word_sub x (word 32)) (word 16):int32 = word_sub x (word 16)`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    MP_TAC(SPECL [`word_add sp (word frame):int32`;`frame:num`;`depth:num`;`total+(frame+16)`]
                 RV32_ZERO_SUBFRAME);
    MP_TAC(SPECL [`word_add sp (word frame):int32`;`frame+16`;`depth:num`;`total+(frame+16)`]
                 RV32_ZERO_SUBFRAME)] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int32 = x`;
    WORD_RULE `word_sub (word_add x (word n)) (word(n+16)):int32 = word_sub x (word 16)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC));;

let RV32_RANDOM_ZERO_TAC frame total =
  SUBGOAL_THEN `nonoverlapping (word 0:int32,1) (word_sub buf (word depth),depth)` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`sp:int32`;mk_small_numeral frame;`depth:num`;total;`buf:int32`]
                        RV32_ZERO_ALIGNED_SUBFRAME) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC; ARITH_TAC];
    ALL_TAC];;
