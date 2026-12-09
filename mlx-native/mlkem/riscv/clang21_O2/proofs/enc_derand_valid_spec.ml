(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_encrypt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_copy_spec.ml";;

let ENC_BYTES256_VALUE_STMT =
 `!a (s:riscvstate). val(read(memory :> bytes256 a) s) = read(memory :> bytes(a,32)) s`;;

let ENC_BYTES256_VALUE = assume_spec ENC_BYTES256_VALUE_STMT;;

let enc_valid_trace k reject depth =
  let local = 896*k+96 in
  let at = enc_reject_inst k reject in
  let work_b = vsubst [mk_small_numeral(depth-local-16),`lo:num`;
     mk_small_numeral(depth-local),`hi:num`; mk_small_numeral depth,`depth:num`]
    `let base = word_sub (sp:int32) (word depth) in
     word_add base (word(if aligned 32 base then lo else hi))` in
  let work = `work:int32` and base = `base:int32` in
  let access op j = vsubst [base,`p:int32`;mk_small_numeral(depth-4*j),`off:num`] op in
  let spills op = mk_list(map (access op) (rev(1--11)),`:32 address_uarch_event`) in
  let copy = enc_copy_trace `coins:int32` (at `word_add work (word vbase):int32`) in
  let trace = at(vsubst
    [spills `EventLoad(word_add (p:int32) (word off),4)`,`loads:(32 address_uarch_event)list`;
     spills `EventStore(word_add (p:int32) (word off),4)`,`stores:(32 address_uarch_event)list`;
     copy,`copytrace:(32 address_uarch_event)list`; mk_small_numeral(reject-4),`jump:num`;
     mk_small_numeral(reject+4),`cleanup:num`]
    `ITLIST APPEND
      [CONS (EventJump(word(pc+ret):int32,ra,T)) loads;
       wipe pc (word_add work (word vbase)) (word 0:int32) (word 64:int32) (word(pc+after2):int32);
       [EventJump(word(pc+wipe2),word(pc+plt_memset),T)];
       wipe pc (word_add work (word 32)) (word 0) (word 64) (word(pc+after1));
       [EventJump(word(pc+wipe1),word(pc+plt_memset),T);
        EventJump(word(pc+jump),word(pc+cleanup),T)];
       body (ct:int32) (ss:int32) (pk:int32) (ek:byte list) pc (work:int32); copytrace; gate pk work pc T; stores] []`) in
  let trace = vsubst [work_b,work; vsubst [mk_small_numeral depth,`d:num`] `word_sub sp (word d):int32`,base] trace in
  list_mk_abs([`ct:int32`;`ss:int32`;`pk:int32`;`coins:int32`;`ek:byte list`;`pc:num`;`sp:int32`;`ra:int32`],trace);;

let ENC_DERAND_VALID_RULE ?(kind=Dec_joint) ?sites k depth inner reject stmt exec gate copy bodyth =
  let num = mk_small_numeral and frame = 896*k+96 in
  let prefixes = enc_reject_inst k reject in
  let room = depth-frame in
  let at = vsubst [num room,`room:num`;num(room-16),`low:num`;num depth,`depth:num`;
     num inner,`inner:num`;num(384*k+32),`pklen:num`;num(384*k),`packed:num`] in
  let mask = prove(at `!base:int32. aligned 16 base ==>
       word_and (word_add base (word room)) (word 4294967264) =
       word_add base (word(if aligned 32 base then low else room))`,
     REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
     W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w))) in
  let mask_aligned = prove(at `!base:int32. aligned 16 base ==>
       aligned 32 (word_add base (word(if aligned 32 base then low else room)):int32)`,
     REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
     W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w))) in
  let prefix = at `num_of_bytelist ek MOD 2 EXP (8*packed)` in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let stack_offsets = flat (map (fun n -> map (fun m ->
    WORD_RULE(vsubst [num n,`n:num`;num m,`m:num`;num(n-m),`d:num`]
      `word_sub (word_add x (word n)) (word m):int32 = word_add x (word d)`))
    [16;inner]) [room-16;room]) in
  let norm = CHECKPK_NORMALIZE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE(WORD_ADD_0::stack_offsets)) THEN
    REWRITE_TAC(WORD_ADD_0::stack_offsets) in
  let rv state args = map (vsubst [st state,`s:riscvstate`]) args in
  let realign = if k = 2 then 14 else 15 in
  let before_gate = realign+4 and after_gate = realign+5 in
  let copied = after_gate+1 and encrypted = after_gate+2 in
  let wipe1 = encrypted+8 and wipe2 = encrypted+15 in
  let wipe = CHECKPK_CALL_MEMSET_TAC exec (vsubst [`64`,`npacked:num`;`64`,`nvector:num`]) in
  let params = match k with 2 -> mlkem512 | 3 -> mlkem768 | _ -> mlkem1024 in
  let ok = CONV_RULE (DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[GSYM params] (SPECL (striplist dest_pair (rhs(concl params)) @ [`ek:byte list`]) ENC_DERAND_EK_CHECK_PREFIX)) in
  let imports = [`mf:int32`;`mc:int32`;`mr:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let nullary label i args =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st i) THEN
    USE_THEN label (MP_TAC o enc_gate_args (st i) (rv i args)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  prove(enc_derand_observation kind sites (enc_derand_case_stmt true stmt),
    MAP_EVERY X_GEN_TAC imports THEN DISCH_THEN (fun th ->
      ENC_GATE_BIND "body" (MATCH_MP (SPECL [`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] bodyth) th) THEN
      let memset=CONJUNCT1(if sites=None then th else CONJUNCT1 th) in
      let lib = if kind=Dec_functional then memset else CONJUNCT2(MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] MEMSET_FULL_CONTRACT) memset) in
      ENC_GATE_BIND "wipe" (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
        (if kind=Dec_functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE)) lib) THEN
      ENC_GATE_BIND "gate" (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] gate) lib)) THEN
    (if kind=Dec_functional then ALL_TAC else EXISTS_TAC (enc_valid_trace k reject depth) THEN X_GEN_TAC `e:(32 address_uarch_event)list`) THEN
    MAP_EVERY X_GEN_TAC [`ct:int32`;`ss:int32`;`pk:int32`;`ek:byte list`;`coins:int32`;`m:byte list`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV THENC DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM (fun th -> if is_imp(concl th) && is_forall(rand(concl th)) then
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP th) else NO_TAC) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC
      (String.lowercase_ascii(name_of reg) ^ "_init") reg)
      [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
    FIRST_ASSUM (fun th -> if rhs(concl th) = `num_of_bytelist ek` then ASSUME_TAC
       (REWRITE_RULE[READ_BYTES_MOD;ARITH_RULE(at `MIN pklen packed = packed`);GSYM READ_COMPONENT_COMPOSE]
        (AP_THM(AP_TERM `(MOD):num->num->num` (REWRITE_RULE[READ_COMPONENT_COMPOSE] th))
                 (at `2 EXP (8*packed)`))) else NO_TAC) THEN
    SUBGOAL_THEN (prefixes(vsubst [prefix,`n:num`] `!i. i < nc ==> (n DIV 2 EXP (12*i)) MOD 2 EXP 12 < 3329`)) ASSUME_TAC THENL
     [MP_TAC ok THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--realign) THEN
    FIRST_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP mask th]) THEN ASSUME_TAC(MATCH_MP mask_aligned th)) THEN
    ASM_CASES_TAC `aligned 32 (base:int32)` THEN
    (POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    RV32_IMAGE_STEPS_TAC exec ((realign+1)--before_gate) THEN
    nullary "gate" before_gate [`pk:int32`;prefix;`read SP s`;`pc:num`;`val(mc:int32)`;`val(mr:int32)`] THEN
    MP_TAC(SPECL (rv after_gate [`read events s`;`read SP s`;`coins:int32`;`read(memory :> bytes256 coins) s`;`pc:num`]) copy) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int copied) THEN
    FIRST_ASSUM(fun th -> let th' = REWRITE_RULE[ENC_BYTES256_VALUE] (AP_TERM `val:int256->num` th) in
      if free_in `coins:int32` (rhs(concl th')) && free_in (st copied) (lhs(concl th')) then
        ASSUME_TAC th' else NO_TAC) THEN
    nullary "body" copied [`ct:int32`;`ss:int32`;`pk:int32`;`ek:byte list`;`m:byte list`;`pc:num`;
                            `val(mr:int32)`;`read SP s`] THEN
    RV32_IMAGE_STEPS_TAC exec ((encrypted+1)--(wipe1-1)) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` wipe1 THEN
    wipe wipe1 THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe1+2)--(wipe2-1)) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` wipe2 THEN
    wipe wipe2 THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe2+2)--(wipe2+16)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    norm THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;
                      WORD_RULE `word_sub (word_add x y) y:int32 = x`] THEN
      norm THEN ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        type_of(lhs(concl th)) = `:(32 address_uarch_event)list`))) THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      norm THEN MONOTONE_MAYCHANGE_TAC]));;

let ENC_DERAND_K2_VALID = assuming_proofs (fun () -> ENC_DERAND_VALID_RULE 2 13552 11648 0x9a18
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  ENC_DERAND_K2_EXEC ENC_DERAND_K2_GATE ENC_DERAND_K2_COPY ENC_DERAND_K2_ENCRYPT);;

let ENC_DERAND_K3_VALID = assuming_proofs (fun () -> ENC_DERAND_VALID_RULE 3 19632 16832 0xcd60
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  ENC_DERAND_K3_EXEC ENC_DERAND_K3_GATE ENC_DERAND_K3_COPY ENC_DERAND_K3_ENCRYPT);;

let ENC_DERAND_K4_VALID = assuming_proofs (fun () -> ENC_DERAND_VALID_RULE 4 26096 22400 0x4758
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
  ENC_DERAND_K4_EXEC ENC_DERAND_K4_GATE ENC_DERAND_K4_COPY ENC_DERAND_K4_ENCRYPT);;
