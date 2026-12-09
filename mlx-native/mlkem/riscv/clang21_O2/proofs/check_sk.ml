(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;

needs "mlkem/riscv/lib/check_sk.ml";;

let checksk_terms rank = checksk_offsets rank 132;;

let CHECKSK_EXEC_RULE rank mc =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1") mc
    (layout_range ("mlkem" ^ string_of_int(256*rank) ^ "_check_sk"));;

let checksk_trace at = at
 `\(sk:int32) (mf:int32) pc (sp:int32) (ra:int32).
   let buf = word_add sp (word(if aligned 32 sp then 544 else 560)) in
   ITLIST APPEND
    [[EventJump (word(pc+ret_insn),ra,T);
      EventLoad (word_add sp (word 608),4); EventLoad (word_add sp (word 612),4);
      EventLoad (word_add sp (word 616),4); EventLoad (word_add sp (word 620),4);
      EventStore (word_add buf (word 28),4); EventStore (word_add buf (word 24),4);
      EventStore (word_add buf (word 20),4); EventStore (word_add buf (word 16),4);
      EventStore (word_add buf (word 12),4); EventStore (word_add buf (word 8),4);
      EventStore (word_add buf (word 4),4); EventStore (buf,4)];
     ENUMERATEL 32 (checkpk_compare_events (word_add sk (word hoff)) buf
                     (pc+loop_start) (pc+loop_branch) (pc+loop_exit) 32);
     hash (word_add sk (word ekoff)) buf (eklen:num) pc (word_sub buf (word 544))
          (word(pc+after_hash):int32);
     [EventJump (word(pc+call_hash),word(pc+mlkem_sha3_256),T);
      EventStore (word_add sp (word 608),4); EventStore (word_add sp (word 612),4);
      EventStore (word_add sp (word 616),4); EventStore (word_add sp (word 620),4)]] []`;;

let CHECKSK_BODY_TAC rank exec compare =
  CHECKSK_HASH_COMPARE_TAC MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
    `rv32im_mlkem_multilevel_O2_load1` MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
    rank exec compare (checksk_terms rank) THEN
  RV32_IMAGE_STEPS_TAC exec (21--39) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let CHECKSK_CORRECT_TAC rank exec compare =
 MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
 DISCH_THEN (fun th -> LABEL_TAC "hash" (MATCH_MP (SPECL [`mf:int32`; `ea:int32`; `el:num`; `ev:num`]
 MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT) th)) THEN
 CHECKSK_BODY_TAC rank exec compare THEN CONJ_TAC THENL
 [CHECKSK_RESULT_TAC; CHECKSK_OFFSETS_TAC THEN MONOTONE_MAYCHANGE_TAC];;

let CHECKSK_FULL_TAC rank exec compare =
 MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
  DISCH_THEN(fun th -> CHECKPK_CHOOSE_TAC "hash" (MATCH_MP (SPECL
    [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL) th)) THEN
  EXISTS_TAC (checksk_trace (checksk_terms rank)) THEN X_GEN_TAC `e:(32 address_uarch_event)list` THEN
 CHECKSK_BODY_TAC rank exec compare THEN REPEAT CONJ_TAC THENL
 [CHECKSK_RESULT_TAC;
 W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1 (conjuncts body)))) THEN
 ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ITLIST; GSYM APPEND_ASSOC; APPEND; APPEND_NIL; WORD_ADD_0] THEN
 CHECKSK_OFFSETS_TAC THEN REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
 CHECKSK_OFFSETS_TAC THEN MONOTONE_MAYCHANGE_TAC];;

let CHECKSK_SAFE_TAC rank = CHECKSK_SAFE_AT_TAC (checksk_terms rank);;
