(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_hash_gate_spec.ml";;

let dec_local_depth k = el (k-2) [992;1344;1824];;

let dec_reject_terms k =
  let gate = dec_gate_terms k and entry = layout("mlkem" ^ string_of_int (256*k) ^ "_dec") in
  let common = dest_small_numeral(gate `invalid:num`) + 4 and frame = dec_local_depth k + 560 in
  let wipe = el(k-2) [800;1120;1600] and buf = if k=2 then 0 else 32 in
  let bindings = ["entry",entry; "frame",frame; "wide",wipe; "keyoff",buf+wipe; "msgoff",buf+wipe+64;
    "wipe1",common+20; "wipe2",common+44; "wipe3",common+68; "ret1",common+24; "ret2",common+48;
    "ret3",common+72; "ret",common+136] @
    map (fun i -> "spill" ^ string_of_int i,frame-4*i) (1--13) in
  fun t -> gate (vsubst(map (fun (x,n) -> mk_small_numeral n,mk_var(x,`:num`)) bindings) t);;

let dec_reject_stmt at = at
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
   ?f. !e ss ct sk ek h pc mc mr stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 4 mf /\
    aligned 16 stackpointer /\ aligned 4 ra /\ LENGTH ek=eklen /\ ~(h=num_of_bytelist(sha3_256 ek)) /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word frame),frame]
                            [sk,sklen;word pc,libmlkem_size;ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\ C_ARGUMENTS [ss;ct;sk] s /\
           read(memory :> bytes(word_add sk (word ekoff),eklen)) s = num_of_bytelist ek /\
           read(memory :> bytes(word_add sk (word hoff),32)) s = h /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ C_RETURN s = word 0xfffffffb /\
           (?e2. read events s = APPEND e2 e /\ e2 = f sk pc (word_sub stackpointer (word frame)) ra /\
             memaccess_inbounds e2 [sk,sklen;word_sub stackpointer (word frame),frame;
               word(pc+rodata_mlk_KeccakF_RoundConstants),192;word(pc+got_memset),4;ea,el]
               [word_sub stackpointer (word frame),frame]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let dec_reject_trace at =
  let spills op = mk_abs(`sp:int32`,mk_list(map(fun i ->
    at(vsubst[mk_var("spill" ^ string_of_int i,`:num`),`off:num`] op)) (rev(1--13)),`:32 address_uarch_event`)) in
  at(vsubst[spills `EventLoad(word_add sp (word off):int32,4)`,`loads:int32->(32 address_uarch_event)list`;
            spills `EventStore(word_add sp (word off):int32,4)`,`stores:int32->(32 address_uarch_event)list`]
    `\(sk:int32) pc (sp:int32) (ra:int32).
      let work = word_add sp (word(if aligned 32 sp then 544 else 560)) in
      ITLIST APPEND
       [CONS (EventJump(word(pc+ret),ra,T)) (loads sp);
        wipe pc (word_add work (word msgoff)) (word 0:int32) (word 64:int32) (word(pc+ret3):int32);
        [EventJump(word(pc+wipe3),word(pc+plt_memset),T)];
        wipe pc (word_add work (word keyoff)) (word 0) (word 64) (word(pc+ret2));
        [EventJump(word(pc+wipe2),word(pc+plt_memset),T)];
        wipe pc (word_add work (word boff)) (word 0) (word wide) (word(pc+ret1));
        [EventJump(word(pc+wipe1),word(pc+plt_memset),T)];
        gate sk work pc F;stores sp] []`);;

let DEC_REJECT_RULE k =
  let at = dec_reject_terms k and exec = rv32_dec_exec k in
  let gate = el(k-2) [MLKEM512_DEC_HASH_GATE; MLKEM768_DEC_HASH_GATE; MLKEM1024_DEC_HASH_GATE] in
  let wipe = CHECKPK_CALL_MEMSET_TAC exec (vsubst[at `wide:num`,`npacked:num`;`64`,`nvector:num`]) in
  let call i = RV32_IMAGE_STEPS_TAC exec ((i-5)--(i-1)) THEN
               RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` i THEN wipe i in
  prove(dec_reject_stmt at,
    MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
    DISCH_THEN(fun lib -> MAP_EVERY (fun (name,th) -> CHECKPK_CHOOSE_TAC name (MATCH_MP
       (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] th) lib))
       ["wipe",MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL; "gate",gate]) THEN
    EXISTS_TAC (dec_reject_trace at) THEN MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ss:int32`;
      `ct:int32`;`sk:int32`;`ek:byte list`;`h:num`;`pc:num`;`mc:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC (dec_local_depth k+560) THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_RETURN;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun r -> ENSURES_PRESERVED_TAC ("initial_" ^ name_of r) r)
      [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--16) THEN
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CHECKSK_ALIGN th])) THEN
    ABBREV_TAC `d = if aligned 32 (sp:int32) then 544 else 560` THEN
    SUBGOAL_THEN `544 <= d /\ d <= 560 /\ 16 divides d` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `aligned 16 (word_add sp (word d):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s16:riscvstate` THEN
    USE_THEN "gate" (MP_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPECL [`read events s16`;`ss:int32`;`ct:int32`;`sk:int32`;`read SP s16`;
                         `ek:byte list`;`h:num`;`pc:num`;`mc:num`;`mr:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;WORD_ADD_0] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_ADD_0] THEN
    RISCV_BIGSTEP_TAC exec "s17" THEN RV32_IMAGE_STEPS_TAC exec [18] THEN
    call 24 THEN call 31 THEN call 38 THEN RV32_IMAGE_STEPS_TAC exec (40--56) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;WORD_ADD_0] THEN
      CHECKSK_OFFSETS_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      CHECKSK_OFFSETS_TAC THEN MONOTONE_MAYCHANGE_TAC]);;

let MLKEM512_DEC_INVALID_HASH = assuming_proofs (fun () -> DEC_REJECT_RULE 2);;
let MLKEM768_DEC_INVALID_HASH = assuming_proofs (fun () -> DEC_REJECT_RULE 3);;
let MLKEM1024_DEC_INVALID_HASH = assuming_proofs (fun () -> DEC_REJECT_RULE 4);;
