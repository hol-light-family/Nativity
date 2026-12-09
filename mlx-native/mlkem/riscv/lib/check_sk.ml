(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/check_pk.ml";;
needs "spec/fips202/fips202.ml";;

let CHECKSK_ALIGN = prove
 (`!sp:int32. aligned 16 sp ==>
      word_and (word_add sp (word 560)) (word 4294967264) =
      word_add sp (word(if aligned 32 sp then 544 else 560))`,
  REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN
  COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)));;

let checksk_loop_start rank =
  layout ("mlkem" ^ string_of_int(256 * rank) ^ "_check_sk") +
  (match rank with 2 -> 72 | 3 | 4 -> 76 | _ -> failwith "checksk_loop_start");;

let checksk_offsets rank return_offset =
  let entry = layout ("mlkem" ^ string_of_int(256 * rank) ^ "_check_sk") in
  let loop = checksk_loop_start rank and packed = 384 * rank in
  let xs = ["sklen",2 * packed + 96; "ekoff",packed; "eklen",packed + 32;
            "hoff",2 * packed + 32; "call_hash",entry + 52; "after_hash",entry + 56;
            "loop_start",loop; "loop_branch",loop + 28; "loop_exit",loop + 32;
            "ret_insn",loop + return_offset] in
  vsubst (map (fun (name,n) -> mk_small_numeral n,mk_var(name,`:num`)) xs);;

let CHECKSK_OFFSETS_TAC =
  let rules = [WORD_RULE `word_sub (word_add x (word 544)) (word 544):int32 = x`;
               WORD_RULE `word_sub (word_add x (word 560)) (word 544):int32 = word_add x (word 16)`;
               GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] in
  SUBGOAL_THEN `d = 544 \/ d = 560` DISJ_CASES_TAC THENL
   [EXPAND_TAC "d" THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC; ALL_TAC] THEN
  POP_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE rules) THEN REWRITE_TAC rules THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let CHECKSK_RESULT_TAC =
  ASM_CASES_TAC `h = num_of_bytelist(sha3_256 ek)` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;;

let CHECKSK_HASH_COMPARE_TAC executable segment image_reads rank exec compare at =
 MAP_EVERY X_GEN_TAC [`sk:int32`; `ek:byte list`; `h:num`; `pc:num`; `addr_memcpy:num`; `addr_randombytes:num`] THEN
 WORD_FORALL_OFFSET_TAC 624 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
 REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
 ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_PRESERVED_TAC "x8" `S0` THEN
 ENSURES_PRESERVED_TAC "x9" `S1` THEN ENSURES_PRESERVED_TAC "x18" `S2` THEN ENSURES_INIT_TAC "s0" THEN
 SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
 SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
   `aligned_bytes_loaded s0 (word(pc+load1)) segment`) ASSUME_TAC THENL
 [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`; `val(mf:int32)`; `addr_randombytes:num`]
                   executable) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
  MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
 RISCV_TRACK_IMAGE_TAC image_reads THEN RV32_IMAGE_STEPS_TAC exec (1--7) THEN
 FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CHECKSK_ALIGN th])) THEN
 ABBREV_TAC `d = if aligned 32 (sp:int32) then 544 else 560` THEN
 SUBGOAL_THEN `544 <= d /\ d <= 560 /\ 16 divides d` STRIP_ASSUME_TAC THENL
 [EXPAND_TAC "d" THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
 SUBGOAL_THEN `aligned 16 (word_add sp (word d):int32)` ASSUME_TAC THENL
 [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec (8--13) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_256):int32` 14 THEN
 RISCV_RESTORE_IMAGE_TAC image_reads `s14:riscvstate` THEN
 USE_THEN "hash" (fun th ->
   let args = [`read A0 s14`; `read A1 s14`; `ek:byte list`; `pc:num`; `addr_memcpy:num`;
               `addr_randombytes:num`; `read SP s14`; `read RA s14`] in
   let args = if name_of(fst(dest_forall(concl th))) = "e" then `read events s14`::args else args in
   MP_TAC(SPECL args th)) THEN
 ANTS_TAC THENL
 [ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN
  REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
    (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
 ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s15" THEN
 RV32_IMAGE_STEPS_TAC exec (if rank = 2 then 16--19 else 60::(16--19)) THEN
 MP_TAC(SPECL [`read events s19`; at `word_add sk (word hoff):int32`; `word_add sp (word d):int32`;
               `32`; `h:num`; `num_of_bytelist(sha3_256 ek)`; `pc:num`] compare) THEN
 ASM_REWRITE_TAC[ARITH_RULE `0 < 32 /\ 32 < 2 EXP 32`] THEN RISCV_BIGSTEP_TAC exec "s20";;

let CHECKSK_SAFE_AT_TAC at fullth =
  MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
  DISCH_THEN(fun c ->
   let full = MATCH_MP (SPECL [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] fullth) c in
   X_CHOOSE_THEN (fst(dest_exists(concl full))) (fun th ->
    let fv = fst(dest_exists(concl full)) in
    EXISTS_TAC fv THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `sk:int32`; `pc:num`; `addr_memcpy:num`;
                         `addr_randombytes:num`; `stackpointer:int32`; `returnaddress:int32`] THEN
    DISCH_TAC THEN REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:riscvstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:(32 address_uarch_event)list`; `sk:int32`;
             at `bytelist_of_num eklen (read(memory :> bytes(word_add sk (word ekoff),eklen)) s0)`;
             at `read(memory :> bytes(word_add sk (word hoff),32)) s0`;
             `pc:num`; `addr_memcpy:num`; `addr_randombytes:num`;
             `stackpointer:int32`; `returnaddress:int32`] th) THEN
    ASM_REWRITE_TAC[LENGTH_BYTELIST_OF_NUM] THEN REWRITE_TAC[ensures] THEN
    DISCH_THEN(MP_TAC o SPEC `s0:riscvstate`) THEN
    ASM_REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN
    SIMP_TAC[READ_COMPONENT_COMPOSE; MOD_LT; READ_BYTES_BOUND_ALT] THEN
    MATCH_MP_TAC RISCV_EVENTUALLY_MONO_AT THEN SIMP_TAC[]) full);;
