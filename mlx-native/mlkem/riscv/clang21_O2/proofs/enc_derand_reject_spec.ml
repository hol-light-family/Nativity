(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_gate_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;

(* Invalid input only reaches the inlined key check and four wipes. The
   frame includes at most 16 bytes of realignment and 16 bytes of vector
   spill space. Neither output nor the coins need any memory premise. *)

let enc_reject_inst k reject =
  let frame = 896*k + 128 in
  let nums = ["packed",384*k; "nc",256*k; "vbase",384*k+32; "frame",frame;
    "entry",layout("mlkem" ^ string_of_int(256*k) ^ "_enc_derand");
    "wipe1",reject+24; "after1",reject+28; "wipe2",reject+48;
    "after2",reject+52; "ret",reject+108] @
    map (fun j -> "spill" ^ string_of_int j,frame-4*j) (1--11) in
  vsubst(map (fun (name,n) -> mk_small_numeral n,mk_var(name,`:num`)) nums);;

let enc_reject_stmt at = at
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
    ?f. !e pk n pc mc mr stackpointer ra.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
      ~(!i. i < nc ==> (n DIV 2 EXP (12*i)) MOD 2 EXP 12 < 3329) /\
      nonoverlapping (pk,packed) (word pc,libmlkem_size) /\
      ALLPAIRS nonoverlapping [word_sub stackpointer (word frame),frame]
                              [pk,packed; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
           (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
                read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
                read A2 s = pk /\ read (memory :> bytes(pk,packed)) s = n /\
                read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
           (\s. read PC s = ra /\ C_RETURN s = word 0xfffffffc /\
                (?e2. read events s = APPEND e2 e /\
                      e2 = f pk pc (word_sub stackpointer (word frame)) ra /\
                      memaccess_inbounds e2
                        [pk,packed; word_sub stackpointer (word frame),frame;
                         word(pc+got_memset),4; ea,el]
                        [word_sub stackpointer (word frame),frame]))
           (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let enc_reject_trace at = at
 `\(pk:int32) pc (sp:int32) (ra:int32).
    let work = word_add sp (word(if aligned 32 sp then 32 else 16)) in
    ITLIST APPEND
     [[EventJump(word(pc+ret),ra,T);
       EventLoad(word_add sp (word spill11),4);
       EventLoad(word_add sp (word spill10),4);
       EventLoad(word_add sp (word spill9),4);
       EventLoad(word_add sp (word spill8),4);
       EventLoad(word_add sp (word spill7),4);
       EventLoad(word_add sp (word spill6),4);
       EventLoad(word_add sp (word spill5),4);
       EventLoad(word_add sp (word spill4),4);
       EventLoad(word_add sp (word spill3),4);
       EventLoad(word_add sp (word spill2),4);
       EventLoad(word_add sp (word spill1),4)];
      wipe pc (word_add work (word vbase)) (word 0:int32) (word 64:int32) (word(pc+after2):int32);
      [EventJump(word(pc+wipe2),word(pc+plt_memset),T)];
      wipe pc (word_add work (word 32)) (word 0) (word 64) (word(pc+after1));
      [EventJump(word(pc+wipe1),word(pc+plt_memset),T)];
      gate pk work pc F;
      [EventStore(word_add sp (word spill11),4);
       EventStore(word_add sp (word spill10),4);
       EventStore(word_add sp (word spill9),4);
       EventStore(word_add sp (word spill8),4);
       EventStore(word_add sp (word spill7),4);
       EventStore(word_add sp (word spill6),4);
       EventStore(word_add sp (word spill5),4);
       EventStore(word_add sp (word spill4),4);
       EventStore(word_add sp (word spill3),4);
       EventStore(word_add sp (word spill2),4);
       EventStore(word_add sp (word spill1),4)]] []`;;

let ENC_REJECT_RULE ?(functional=false) k reject exec gate =
  let at = enc_reject_inst k reject in
  let frame = 896*k + 128 in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let realign = if k = 2 then 14 else 15 in
  let before_gate = realign+4 in
  let wipe1 = before_gate+8 and wipe2 = before_gate+15 in
  let wipe = CHECKPK_CALL_MEMSET_TAC exec
    (vsubst [`64`,`npacked:num`;`64`,`nvector:num`]) in
  let stmt=enc_reject_stmt at in
  prove((if functional then dec_correct_stmt stmt else stmt),
    MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
    DISCH_THEN (fun lib ->
      ENC_GATE_BIND "wipe" (MATCH_MP (SPECL
        [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
                                  else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE)) lib) THEN
      ENC_GATE_BIND "gate" (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] gate) lib)) THEN
    (if functional then ALL_TAC else EXISTS_TAC (enc_reject_trace at) THEN X_GEN_TAC `e:(32 address_uarch_event)list`) THEN
    MAP_EVERY X_GEN_TAC [`pk:int32`;`n:num`;`pc:num`;`mc:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC frame THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (String.lowercase_ascii(name_of reg) ^ "_init") reg)
     [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--realign) THEN
    FIRST_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CHECKPK2_BUFFER_ADDRESS th])) THEN
    ASM_CASES_TAC `aligned 32 (sp:int32)` THEN (POP_ASSUM (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    RV32_IMAGE_STEPS_TAC exec ((realign+1)--before_gate) THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state before_gate) THEN
    USE_THEN "gate" (MP_TAC o enc_gate_args (state before_gate)
      (map (vsubst [state before_gate,`s:riscvstate`])
       [`pk:int32`;`n:num`;`read SP s`;`pc:num`;`mc:num`;`mr:num`])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(before_gate+1)) THEN
    RV32_IMAGE_STEPS_TAC exec ((before_gate+2)--(wipe1-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` wipe1 THEN wipe wipe1 THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe1+2)--(wipe2-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` wipe2 THEN wipe wipe2 THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe2+2)--(wipe2+16)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CHECKPK_NORMALIZE_TAC THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts body)))) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ITLIST; GSYM APPEND_ASSOC; APPEND; APPEND_NIL] THEN
      CHECKPK_NORMALIZE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      MONOTONE_MAYCHANGE_TAC]));;

let ENC_DERAND_K2_REJECT = assuming_proofs (fun () -> ENC_REJECT_RULE 2 0x9a18 ENC_DERAND_K2_EXEC ENC_DERAND_K2_GATE);;
let ENC_DERAND_K3_REJECT = assuming_proofs (fun () -> ENC_REJECT_RULE 3 0xcd60 ENC_DERAND_K3_EXEC ENC_DERAND_K3_GATE);;
let ENC_DERAND_K4_REJECT = assuming_proofs (fun () -> ENC_REJECT_RULE 4 0x4758 ENC_DERAND_K4_EXEC ENC_DERAND_K4_GATE);;
