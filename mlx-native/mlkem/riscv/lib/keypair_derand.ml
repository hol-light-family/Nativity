(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/keypair_pack.ml";;
needs "mlkem/riscv/lib/keypair_enc_frame.ml";;
needs "lib/layout.ml";;

let rv32_keypair_derand_image_events name =
  let equation =
 `rv32_keypair_derand_events entry callee body finish pre pksize de ce he
                             (pk:int32) (sk:int32) (coins:int32) pc stackpointer ra (rho:num) =
   let sp = word_sub stackpointer (word 32):int32 in
   let ip = \ofs. word(pc + (entry + ofs)):int32 in
   let called = APPEND (de pk sk coins pc sp (ip 44) rho)
     [EventJump(ip 40,word(pc+callee),T);
      EventStore(word_add sp (word 12),4); EventStore(word_add sp (word 16),4);
      EventStore(word_add sp (word 20),4); EventStore(word_add sp (word 24),4);
      EventStore(word_add sp (word 28),4)] in
   let copied = APPEND (ce pc (word_add sk (word pre)) pk (word pksize:int32) (ip(body+20)))
     (APPEND [EventJump(ip(body+16),word(pc+plt_memcpy),T); EventJump(ip 48,ip body,T)] called) in
   let hashed = APPEND (he pk (word_add sk (word(pre+pksize))) pksize pc
                            (word_sub sp (word 544)) (ip(finish-20)))
     (CONS (EventJump(ip(finish-24),word(pc+mlkem_sha3_256),T)) copied) in
   let saved = APPEND (ce pc (word_add sk (word(pre+pksize+32))) (word_add coins (word 32))
                            (word 32) (ip finish))
     (CONS (EventJump(ip(finish-4),word(pc+plt_memcpy),T)) hashed) in
   APPEND [EventJump(ip(finish+28),ra,T);
           EventLoad(word_add sp (word 12),4); EventLoad(word_add sp (word 16),4);
           EventLoad(word_add sp (word 20),4); EventLoad(word_add sp (word 24),4);
           EventLoad(word_add sp (word 28),4)] saved` in
  let head,args = strip_comb(lhs equation) in
  let op = try mk_mconst(name,type_of head) with Failure _ -> mk_var(name,type_of head) in
  new_definition(mk_eq(list_mk_comb(op,args),rhs equation));;

let RV32_KEYPAIR_IMAGE_DERAND_ENTER_TAC init imports events functional safe k subst =
  imports THEN
  (if functional then ALL_TAC else
    let f,args = strip_comb(lhs(concl(SPEC_ALL events))) in
    EXISTS_TAC(vsubst subst (list_mk_comb(f,fst(chop_list 9 args))))) THEN
  MAP_EVERY X_GEN_TAC ((if functional then [] else [`e:(32 address_uarch_event)list`]) @ [`pk:int32`; `sk:int32`;
                       `coins:int32`; `d:byte list`] @ (if safe then [] else [`z:byte list`]) @ [`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC 32 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `local:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
    ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES;
    WORD_RULE `word_sub (word_add sp n) n:int32 = sp`] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th = `sp:int32 = local`)) THEN
  SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  (if k=3 then ALL_TAC else
    SUBGOAL_THEN `nonoverlapping (word 0:int32,1) (word_sub sp (word depth),depth)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add sp (word 32):int32`;`32`;`depth:num`;`MAX depth 544+32`] RV32_ZERO_SUBFRAME) THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int32 = x`] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC]) THEN
  init;;

let rv32_keypair_derand_image_rule wrapper init reads got imports events functional safe variant k params stmt =
  let symbol = "mlkem"^string_of_int variant and n = mk_small_numeral in
  let entry = layout(symbol^"_keypair_derand") and callee = layout(symbol^"_indcpa_keypair_derand") in
  let subst = [parse_term symbol,`params:num#num#num#num#num`; n entry,`entry:num`;
    n callee,`callee:num`; n (if k=2 then 96 else 100),`body:num`;
    n (if k=2 then 156 else 164),`finish:num`; n (384*k),`pre:num`; n (384*k+32),`pksize:num`] in
  let exec = wrapper (symbol^"_keypair_derand")
  and lengths = RV32_KEYPAIR_LENGTHS subst params and last = if k=2 then 33 else 34 in
  prove(stmt,
    RV32_KEYPAIR_IMAGE_DERAND_ENTER_TAC init imports events functional safe k subst THEN RV32_IMAGE_STEPS_TAC exec (1--10) THEN
    RV32_JALR_STEP_TAC exec (vsubst subst `word(pc+callee):int32`) 11 THEN
    RISCV_RESTORE_IMAGE_TAC reads `s11:riscvstate` THEN
    RV32_RANDOM_CALL_TAC exec "indcpa"
      (rv32_keypair_call_args functional [`pk:int32`; `sk:int32`; `coins:int32`; `d:byte list`;
       `pc:num`; `sp:int32`; `read RA s`]) 12 THEN
    RV32_IMAGE_STEPS_TAC exec (13--14) THEN RV32_KEYPAIR_IMAGE_PACK_TAC reads got ~functional ~safe exec k subst lengths `sp:int32` 15 THEN
    RV32_IMAGE_STEPS_TAC exec (last--(last+7)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN (if functional then RV32_KEYPAIR_SERIALIZE_TAC k params lengths else
    (if safe then ALL_TAC else GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [RV32_KEYPAIR_SERIALIZE_TAC k params lengths; ALL_TAC]) THEN
    REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      events; LET_DEF; LET_END_DEF;
      WORD_RULE `word_sub (word_add x (word 32)) (word 32):int32 = x`;
      GSYM APPEND_ASSOC; APPEND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
