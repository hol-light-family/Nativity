(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/random_wrapper.ml";;
needs "mlkem/riscv/lib/keypair_enc_frame.ml";;
needs "lib/layout.ml";;

let rv32_inline_enc_events_definition name rng =
  let equation =
 `rv32_enc_random_events entry callee re de (ct:int32) (ss:int32) (pk:int32)
                         (ek:byte list) pc stackpointer ra failed =
   let sp = word_sub stackpointer (word 64):int32 in
   let buf = word_and sp (word 4294967264) in
   let ip = \ofs. word(pc + (entry + ofs)):int32 in
   let before = APPEND (re pc buf (word 32:int32) (ip 60))
       [EventJump (ip 56,word(pc+rng),T);
        EventStore (word_add sp (word 44),4); EventStore (word_add sp (word 48),4);
        EventStore (word_add sp (word 52),4); EventStore (word_add sp (word 56),4);
        EventStore (word_add sp (word 60),4)] in
   let after = if failed then
       APPEND [EventJump(ip 68,ip 96,T); EventJump(ip 60,ip 64,F)] before
     else APPEND (de ct ss pk buf ek pc buf (ip 96))
       (APPEND [EventJump(ip 92,word(pc+callee),T); EventJump(ip 60,ip 72,T)] before) in
   APPEND [EventJump (ip 160,ra,T);
           EventLoad (word_add sp (word 44),4); EventLoad (word_add sp (word 48),4);
           EventLoad (word_add sp (word 52),4); EventLoad (word_add sp (word 56),4);
           EventLoad (word_add sp (word 60),4);
           EventStore (word_add buf (word 12),4); EventStore (word_add buf (word 8),4);
           EventStore (word_add buf (word 4),4); EventStore (buf,4);
           EventStore (word_add buf (word 28),4); EventStore (word_add buf (word 24),4);
           EventStore (word_add buf (word 20),4); EventStore (word_add buf (word 16),4)] after` in
  let head,args = strip_comb(lhs equation) in
  let op = try mk_mconst(name,type_of head) with Failure _ -> mk_var(name,type_of head) in
  new_definition(mk_eq(list_mk_comb(op,args),vsubst[rng,`rng:num`](rhs equation)));;

let RV32_INLINE_ENC_ENTER_TAC intro rng contract events variant entry callee exec =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN
      `de:int32->int32->int32->int32->byte list->num->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "derand") o REWRITE_RULE[contract])
    (fun th -> X_CHOOSE_THEN
      `re:num->int32->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "rng")
      (MATCH_MP (SPEC_ALL rng) th))) THEN
  EXISTS_TAC (list_mk_comb(events,[entry;callee;
    `re:num->int32->int32->int32->(32 address_uarch_event)list`;
    `de:int32->int32->int32->int32->byte list->num->int32->int32->(32 address_uarch_event)list`])) THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `ct:int32`; `ss:int32`;
                        `pk:int32`; `ek:byte list`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `buf:int32`] THEN
  intro 64 THEN
  (if variant = 512 then ALL_TAC else RV32_RANDOM_ZERO_TAC 64 `depth:num`) THEN
  RV32_IMAGE_STEPS_TAC exec (1--14) THEN
  RV32_JALR_STEP_TAC exec `word(pc+plt_randombytes):int32` 15 THEN
  RV32_RANDOM_CALL_TAC exec "rng"
    [`read events s`; `pc:num`; `read A0 s`; `read A1 s`; `read RA s`] 16;;

let RV32_INLINE_ENC_TRACE_TAC events =
  REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
    events; LET_DEF; LET_END_DEF;
    WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32 = sp`;
    COND_ID; GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let rv32_inline_enc_rule wrapper intro reads rng contract events safe variant stmt =
  let symbol = "mlkem" ^ string_of_int variant ^ "_enc" in
  let exec = wrapper symbol
  and entry = mk_small_numeral(layout symbol)
  and callee = mk_small_numeral(layout (symbol ^ "_derand")) in
  prove (stmt,
    RV32_INLINE_ENC_ENTER_TAC intro rng contract (fst(strip_comb(lhs(concl(SPEC_ALL events))))) variant entry callee exec THEN
    ASM_CASES_TAC `read A0 s16 = word 0` THENL
     [RV32_IMAGE_STEPS_TAC exec (17--22) THEN
      RV32_JALR_STEP_TAC exec (vsubst[callee,`callee:num`]
        `word(pc+callee):int32`) 23 THEN
      (if safe then ALL_TAC else X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC
        (SPECL [`s23:riscvstate`; `buf:int32`; `32`] RV32_RANDOM_BYTES)) THEN
      RISCV_RESTORE_IMAGE_TAC reads `s23:riscvstate` THEN
      RV32_RANDOM_CALL_TAC exec "derand"
        ([`read events s`; `ct:int32`; `ss:int32`; `pk:int32`; `ek:byte list`;
         `buf:int32`] @ (if safe then [] else [`m:byte list`]) @ [`pc:num`; `buf:int32`; `read RA s`]) 24 THEN
      RV32_IMAGE_STEPS_TAC exec (25--41) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN (if safe then ALL_TAC else CONJ_TAC THENL
       [DISJ2_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:byte list` THEN ASM_SIMP_TAC[];ALL_TAC]) THEN
        REWRITE_TAC[MESON[] `((if p then a else b) = c) <=> (if p then a = c else b = c)`;
          WORD_REDUCE_CONV `(word 0:int32) = word 4294967293`;
          WORD_REDUCE_CONV `(word 4294967292:int32) = word 4294967293`] THEN
        RV32_INLINE_ENC_TRACE_TAC events;
      RV32_IMAGE_STEPS_TAC exec (17--36) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN RV32_INLINE_ENC_TRACE_TAC events]);;
