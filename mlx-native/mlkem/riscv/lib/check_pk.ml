(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/calls.ml";;
needs "lib/riscv/full.ml";;
needs "lib/riscv/image_memory.ml";;
needs "mlkem/riscv/lib/check_pk_compare.ml";;
needs "lib/layout.ml";;

let CHECKPK_ALIGNED_16_32_STMT =
  `(!x:int32. aligned 16 x <=> word_and x (word 15) = word 0) /\
   (!x:int32. aligned 32 x <=> word_and x (word 31) = word 0)`;;

let CHECKPK_ALIGNED_16_32 = prove
 (CHECKPK_ALIGNED_16_32_STMT,
  CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`x:int32`; `4`] (CONJUNCT1 WORD_AND_MASK_WORD));
    MP_TAC(ISPECL [`x:int32`; `5`] (CONJUNCT1 WORD_AND_MASK_WORD))] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIVIDES_MOD; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x MOD 16 < 16`; ARITH_RULE `x MOD 32 < 32`;
           ARITH_RULE `x < 16 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 32 ==> x < 2 EXP 32`]);;

let CHECKPK2_BUFFER_ADDRESS_STMT =
  `!sp:int32.
        aligned 16 sp
        ==> word_and (word_add sp (word 32)) (word 4294967264) =
            word_add sp (word(if aligned 32 sp then 32 else 16))`;;

let CHECKPK2_BUFFER_ADDRESS = prove
 (CHECKPK2_BUFFER_ADDRESS_STMT,
  REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN
  COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
  W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)));;

(* The three public checks have the same loops and call sequence. RV32
   uses two ADDIs for the larger frames and two instructions to form 2048.
   Each application steps the decode rules from its own ELF text slice. *)
let checkpk_loop_start rank =
  layout ("mlkem" ^ string_of_int(256 * rank) ^ "_check_pk") +
  (match rank with 2 -> 0x5c | 3 | 4 -> 0x60
   | _ -> failwith "checkpk_loop_start: unsupported parameter set");;

let checkpk_terms rank =
  let coeffs = 256 * rank and packed = 384 * rank in
  let frame = 2 * coeffs + packed + 96 in
  let loop = checkpk_loop_start rank in
  let wipe2 = loop + (if rank = 4 then 120 else 116) in
  let target name = layout ("mlkem" ^ string_of_int coeffs ^ "_polyvec_" ^ name) in
  let sizes =
   ["ncoeffs",coeffs; "npacked",packed; "nvector",2 * coeffs;
    "voff",packed + 32; "spill_ra",frame - 4; "spill_fp",frame - 8;
    "spill_s1",frame - 12; "spill_s2",frame - 16;
    "call_dec",loop - 48; "after_dec",loop - 44; "target_dec",target "frombytes";
    "call_red",loop - 36; "after_red",loop - 32; "target_red",target "reduce";
    "call_enc",loop - 16; "after_enc",loop - 12; "target_enc",target "tobytes";
    "loop_start",loop; "loop_branch",loop + 28; "loop_exit",loop + 32;
    "call_wipe1",loop + 92; "after_wipe1",loop + 96;
    "call_wipe2",wipe2; "after_wipe2",wipe2 + 4; "ret_insn",wipe2 + 32] in
  vsubst (map (fun (name,n) -> mk_small_numeral n,mk_var(name,`:num`)) sizes);;

let checkpk_list at =
 (at `list_of_seq (\i. word(((n DIV 2 EXP (12 * i)) MOD 2 EXP 12) MOD 3329):int16) ncoeffs`);;

let checkpk_encoding at =
 (at `num_of_wordlist(MAP (word_zx:int16->12 word)
   (list_of_seq (\i. word(((n DIV 2 EXP (12 * i)) MOD 2 EXP 12) MOD 3329)) ncoeffs))`);;

let CHECKPK_CALLEE_TAC exec name i data =
  let s = mk_var ("s" ^ string_of_int i,`:riscvstate`) in
  let at = vsubst [s,`s:riscvstate`] in
  USE_THEN name (fun th ->
    let args = data @ [`pc:num`; `addr_memcpy:num`; `val(mf:int32)`;
                       `addr_randombytes:num`; `read SP s`; `read RA s`] in
    let args = if name_of(fst(dest_forall(concl th))) = "e"
               then `read events s`::args else args in
    MP_TAC(SPECL (map at args) th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS; PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1));;

let CHECKPK_CALL_MEMSET_TAC exec at i =
  let s = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let in_state = vsubst[s,`s:riscvstate`] in
  let lengths = map WORD_REDUCE_CONV [(at `val(word npacked:int32)`); (at `val(word nvector:int32)`)] in
  USE_THEN "wipe" (fun th ->
    let args = [`pc:num`; `read A0 s`; `read A1 s`; `read A2 s`; `read RA s`] in
    let args = if name_of(fst(dest_forall(concl th))) = "e"
               then `read events s`::args else args in
    MP_TAC(SPECL (map in_state args) th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC lengths THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC (C_ARGUMENTS::C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::lengths) THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int (i+1));;

let CHECKPK_CHOOSE_TAC name th =
  let fv = fst(dest_exists(concl th)) in
  X_CHOOSE_THEN (mk_var(name,type_of fv)) (LABEL_TAC name) th;;

let checkpk_trace at =
 (at `\(pk:int32) (mf:int32) pc (sp:int32) (ra:int32).
   let work = word_add sp (word(if aligned 32 sp then 32 else 16)) in
   let buf = word_add work (word 32) and v = word_add work (word voff) in
   let tmp = word_sub work (word 16) in
   ITLIST APPEND [[EventJump (word(pc + ret_insn),ra,T);
          EventLoad (word_add sp (word spill_s2),4); EventLoad (word_add sp (word spill_s1),4);
          EventLoad (word_add sp (word spill_fp),4); EventLoad (word_add sp (word spill_ra),4)];
         wipe pc v (word 0:int32) (word nvector:int32) (word(pc+after_wipe2):int32);
         [EventJump (word(pc+call_wipe2),word(pc+plt_memset),T)];
         wipe pc buf (word 0) (word npacked) (word(pc+after_wipe1));
         [EventJump (word(pc+call_wipe1),word(pc+plt_memset),T)];
         ENUMERATEL npacked (checkpk_compare_events pk buf (pc+loop_start) (pc+loop_branch) (pc+loop_exit) npacked);
         enc v buf pc tmp (word(pc+after_enc):int32);
         [EventJump (word(pc+call_enc),word(pc+target_enc),T)];
         red v pc tmp (word(pc+after_red):int32);
         [EventJump (word(pc+call_red),word(pc+target_red),T)];
         dec pk v pc tmp (word(pc+after_dec):int32);
         [EventJump (word(pc+call_dec),word(pc+target_dec),T);
          EventStore (word_add sp (word spill_s2),4); EventStore (word_add sp (word spill_s1),4);
          EventStore (word_add sp (word spill_fp),4); EventStore (word_add sp (word spill_ra),4)]] []`);;

let CHECKPK_SPLIT_SP_TAC =
  SUBGOAL_THEN `b = 16 \/ b = 32` DISJ_CASES_TAC THENL
 [EXPAND_TAC "b" THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC; ALL_TAC] THEN
 POP_ASSUM SUBST_ALL_TAC;;

let CHECKPK_NORMALIZE_TAC =
  let addr = [WORD_RULE `word_sub (word_add x (word 16)) (word 16):int32 = x`;
              WORD_RULE `word_sub (word_add x (word 32)) (word 16):int32 = word_add x (word 16)`;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] in
  RULE_ASSUM_TAC(REWRITE_RULE addr) THEN REWRITE_TAC addr THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

let CHECKPK_SEGMENT_BODY_TAC segment got_memset loaded image_reads rank exec compare =
 let at = checkpk_terms rank in
 MAP_EVERY X_GEN_TAC [`pk:int32`; `n:num`; `pc:num`; `addr_memcpy:num`; `addr_randombytes:num`] THEN
 WORD_FORALL_OFFSET_TAC (896 * rank + 96) THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
 REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
             ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
 ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
 ENSURES_PRESERVED_TAC "x8" `S0` THEN ENSURES_PRESERVED_TAC "x9" `S1` THEN
 ENSURES_PRESERVED_TAC "x18" `S2` THEN ENSURES_INIT_TAC "s0" THEN
 SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
 FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP got_memset) THEN
 SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
   `aligned_bytes_loaded s0 (word(pc+load1)) segment`)
 ASSUME_TAC THENL
 [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`; `val(mf:int32)`; `addr_randombytes:num`]
                   loaded) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
  MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
 RISCV_TRACK_IMAGE_TAC image_reads THEN
 RV32_IMAGE_STEPS_TAC exec (if rank = 2 then 1--7 else 70::(1--7)) THEN
 FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CHECKPK2_BUFFER_ADDRESS th])) THEN
  ABBREV_TAC `b = if aligned 32 (sp:int32) then 32 else 16` THEN
  SUBGOAL_THEN `b <= 32 /\ 16 <= b /\ 16 divides b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add sp (word b):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (8--11) THEN
  RV32_JALR_STEP_TAC exec (at `word(pc + target_dec):int32`) 12 THEN
  RISCV_RESTORE_IMAGE_TAC image_reads `s12:riscvstate` THEN
 CHECKPK_CALLEE_TAC exec "dec" 12 [`read A0 s`; `read A1 s`; `n:num`] THEN
 RV32_IMAGE_STEPS_TAC exec (14--15) THEN
 RV32_JALR_STEP_TAC exec (at `word(pc + target_red):int32`) 16 THEN
 RISCV_RESTORE_IMAGE_TAC image_reads `s16:riscvstate` THEN
 CHECKPK_CALLEE_TAC exec "red" 16 [`read A0 s`; `\i. word((n DIV 2 EXP (12 * i)) MOD 2 EXP 12):int16`] THEN
 SUBGOAL_THEN (at `read (memory :> bytes(word_add (word_add sp (word b)) (word voff),nvector)) s17 =
 num_of_wordlist(list_of_seq (\i. word(((n DIV 2 EXP (12 * i)) MOD 2 EXP 12) MOD 3329):int16) ncoeffs)`) ASSUME_TAC THENL
 [REWRITE_TAC[ARITH_RULE (at `nvector = 2 * ncoeffs`)] THEN MATCH_MP_TAC CHECKPK_BYTES16_LIST THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC CHECKPK_REDUCED THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec (18--21) THEN
 RV32_JALR_STEP_TAC exec (at `word(pc + target_enc):int32`) 22 THEN
 RISCV_RESTORE_IMAGE_TAC image_reads `s22:riscvstate` THEN
 CHECKPK_CALLEE_TAC exec "enc" 22 [`read A0 s`; `read A1 s`; checkpk_list at] THEN
 RULE_ASSUM_TAC(REWRITE_RULE[CHECKPK_LIST_PROPS]) THEN RV32_IMAGE_STEPS_TAC exec (24--26) THEN
 MP_TAC(SPECL [`read events s26`; `pk:int32`; `word_add (word_add sp (word b)) (word 32):int32`; (at `npacked:num`); `n:num`; checkpk_encoding at; `pc:num`] compare) THEN
 ASM_REWRITE_TAC[ARITH_RULE (at `0 < npacked /\ npacked < 2 EXP 32`)] THEN
 RISCV_BIGSTEP_TAC exec "s27" THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec (28--32) THEN
 RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 33 THEN
 CHECKPK_CALL_MEMSET_TAC exec at 33 THEN
 RV32_IMAGE_STEPS_TAC exec (if rank = 4 then 71::(35--39) else 35--39) THEN
 RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 40 THEN
 CHECKPK_CALL_MEMSET_TAC exec at 40 THEN
 SUBGOAL_THEN (at `n < 2 EXP (12 * ncoeffs)`) ASSUME_TAC THENL
 [REWRITE_TAC[ARITH_RULE (at `12 * ncoeffs = 8 * npacked`)] THEN
  UNDISCH_THEN (at `read(memory :> bytes(pk,npacked)) s41 = n`) (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC] THEN
 RV32_IMAGE_STEPS_TAC exec (42--49) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let CHECKPK_RESULT_TAC =
  REWRITE_TAC[GSYM (NUM_REDUCE_CONV `2 EXP 12`)] THEN ASM_SIMP_TAC[CHECKPK_REENCODE];;

let CHECKPK_CORRECT_WITH_TAC body wipe rank exec compare dec red enc =
  MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
  DISCH_THEN(fun th -> LABEL_TAC "wipe" (MATCH_MP (SPECL
    [`mf:int32`; `ea:int32`; `el:num`; `ev:num`]
    wipe) th)) THEN
  LABEL_TAC "dec" dec THEN
  LABEL_TAC "red" red THEN
  LABEL_TAC "enc" enc THEN
  body rank exec compare THEN CONJ_TAC THENL
   [CHECKPK_RESULT_TAC;
    CHECKPK_SPLIT_SP_TAC THEN CHECKPK_NORMALIZE_TAC THEN MONOTONE_MAYCHANGE_TAC];;

let CHECKPK_FULL_WITH_TAC body wipe rank exec compare dec red enc =
  MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
 DISCH_THEN(fun th -> ASSUME_TAC th THEN CHECKPK_CHOOSE_TAC "wipe"
  (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
              wipe) th)) THEN
 CHECKPK_CHOOSE_TAC "dec" dec THEN
 CHECKPK_CHOOSE_TAC "red" red THEN
 CHECKPK_CHOOSE_TAC "enc" enc THEN
 EXISTS_TAC (checkpk_trace (checkpk_terms rank)) THEN X_GEN_TAC `e:(32 address_uarch_event)list` THEN
  body rank exec compare THEN REPEAT CONJ_TAC THENL
   [CHECKPK_RESULT_TAC;
    W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1 (conjuncts body)))) THEN
 ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ITLIST; GSYM APPEND_ASSOC; APPEND; APPEND_NIL] THEN
    CHECKPK_SPLIT_SP_TAC THEN CHECKPK_NORMALIZE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
    CHECKPK_SPLIT_SP_TAC THEN CHECKPK_NORMALIZE_TAC THEN MONOTONE_MAYCHANGE_TAC];;
