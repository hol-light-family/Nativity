(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_compare_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_sk.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let dec_gate_terms k =
  let entry = layout("mlkem" ^ string_of_int(256*k) ^ "_dec") in
  let loop = entry + (if k=2 then 124 else 132) in
  let branch = loop+92 in
  let numbers = ["start",entry+64; "call",entry+100; "after",entry+104;
    "loop",loop; "back",loop+28; "tail",loop+32; "branch",branch; "valid",branch+4;
    "invalid",branch+(if k=2 then 112 else 108); "boff",(if k=2 then 0 else 32);
    "ekoff",384*k; "eklen",384*k+32; "hoff",768*k+32; "zoff",(if k=2 then 0 else 2047);
    "sklen",768*k+96] in
  let regs = zip (if k=2 then [`S3`;`S4`;`S5`;`S3`] else [`A2`;`S3`;`S4`;`S6`])
                 (map (fun x -> mk_var(x,type_of `A0`)) ["skreg";"hreg";"ekreg";"zreg"]) in
  vsubst(regs @ map (fun (name,n) -> mk_small_numeral n,mk_var(name,`:num`)) numbers);;

let dec_gate_stmt at = at
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f. !e ss ct sk sp ek h pc mc mr.
      let buf = word_add sp (word boff):int32 in
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\ LENGTH ek = eklen /\
      nonoverlapping (buf,32) (word_sub sp (word 544),544) /\
      ALLPAIRS nonoverlapping [buf,32;word_sub sp (word 544),544]
          [sk,sklen;word pc,libmlkem_size;ea,el]
      ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
             read PC s = word(pc+start) /\ read SP s = sp /\ C_ARGUMENTS [ss;ct;sk] s /\
             read(memory :> bytes(word_add sk (word ekoff),eklen)) s = num_of_bytelist ek /\
             read(memory :> bytes(word_add sk (word hoff),32)) s = h /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. let ok = h = num_of_bytelist(sha3_256 ek) in
             read PC s = word(pc+(if ok then valid else invalid)) /\
             read S1 s = ss /\ read S2 s = ct /\ read skreg s = sk /\
             read ekreg s = word_add sk (word ekoff) /\ read hreg s = word_add sk (word hoff) /\
             read zreg s = word_add sk (word zoff) /\
             (?e2. read events s = APPEND e2 e /\ e2 = f sk sp pc ok /\
                   memaccess_inbounds e2 [sk,sklen;buf,32;word_sub sp (word 544),544;
                     word(pc+rodata_mlk_KeccakF_RoundConstants),192;word(pc+got_memset),4;ea,el]
                     [buf,32;word_sub sp (word 544),544]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6] ,,
         MAYCHANGE [memory :> bytes(buf,32);memory :> bytes(word_sub sp (word 544),544)])`;;

let dec_gate_trace at = at
 `\(sk:int32) (sp:int32) pc ok.
    let buf = word_add sp (word boff) in
    ITLIST APPEND
      [[EventJump(word(pc+branch),word(pc+(if ok then valid else invalid)),~ok);
        EventStore(word_add buf (word 28),4);EventStore(word_add buf (word 24),4);
        EventStore(word_add buf (word 20),4);EventStore(word_add buf (word 16),4);
        EventStore(word_add buf (word 12),4);EventStore(word_add buf (word 8),4);
        EventStore(word_add buf (word 4),4);EventStore(buf,4)];
       ENUMERATEL 32 (checkpk_compare_events (word_add sk (word hoff)) buf
                          (pc+loop) (pc+back) (pc+tail) 32);
       hash (word_add sk (word ekoff)) buf (eklen:num) pc (word_sub sp (word 544)) (word(pc+after):int32);
       [EventJump(word(pc+call),word(pc+mlkem_sha3_256),T)]] []`;;

let RV32_DEC_HASH_BRANCH_STMT =
 `!a b:int32. (word_and a (word 255) = word_and b (word 255) <=>
                 word_and (word_xor a b) (word 255) = word 0)`;;

let RV32_DEC_HASH_BRANCH = assume_spec RV32_DEC_HASH_BRANCH_STMT;;

let DEC_GATE_RULE trace k =
  let at = dec_gate_terms k and exec = rv32_dec_exec k in
  let compare = el(k-2) [MLKEM512_DEC_HASH_COMPARE; MLKEM768_DEC_HASH_COMPARE; MLKEM1024_DEC_HASH_COMPARE] in
  let last = if k=2 then 16 else 18 in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] in
  let joint = dec_gate_stmt at in
  prove((if trace then joint else dec_correct_stmt joint),
    MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
    DISCH_THEN(fun lib ->
      let put,hash = if trace then CHECKPK_CHOOSE_TAC "hash",MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL
                     else LABEL_TAC "hash",MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT in
      put(MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] hash) lib)) THEN
    (if trace then EXISTS_TAC(dec_gate_trace at) else ALL_TAC) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;C_ARGUMENTS;ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;
                MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_ADD_0] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--9) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_256):int32` 10 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s10:riscvstate` THEN
    let args = [`read A0 s10`;`read A1 s10`;`ek:byte list`;
                  `pc:num`;`mc:num`;`mr:num`;`read SP s10`;`read RA s10`] in
    USE_THEN "hash" (MP_TAC o SPECL (if trace then `read events s10`::args else args)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s11" THEN
    RV32_IMAGE_STEPS_TAC exec (12--last) THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    MP_TAC(SPECL [mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state last);
      at `word_add sk (word hoff):int32`;at `word_add sp (word boff):int32`;`32`;`h:num`;`num_of_bytelist(sha3_256 ek)`;`pc:num`] compare) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0<32 /\ 32<2 EXP 32`;WORD_ADD_0] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(last+1)) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    ABBREV_TAC (vsubst [state(last+1),`s:riscvstate`] `lo0:int32 = read A0 s`) THEN
    ABBREV_TAC (vsubst [state(last+1),`s:riscvstate`] `lo1:int32 = read A1 s`) THEN
    RV32_IMAGE_STEPS_TAC exec ((last+2)--(last+13)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[RV32_DEC_HASH_BRANCH] THEN
    ASM_CASES_TAC `h = num_of_bytelist(sha3_256 ek)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    (if trace then W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;WORD_ADD_0] THEN
    CHECKPK_NORMALIZE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC else ALL_TAC));;

let MLKEM512_DEC_HASH_GATE = assuming_proofs (fun () -> DEC_GATE_RULE true 2);;
let MLKEM768_DEC_HASH_GATE = assuming_proofs (fun () -> DEC_GATE_RULE true 3);;
let MLKEM1024_DEC_HASH_GATE = assuming_proofs (fun () -> DEC_GATE_RULE true 4);;

let MLKEM512_DEC_HASH_GATE_CORRECT = assuming_proofs (fun () -> DEC_GATE_RULE false 2);;
let MLKEM768_DEC_HASH_GATE_CORRECT = assuming_proofs (fun () -> DEC_GATE_RULE false 3);;
let MLKEM1024_DEC_HASH_GATE_CORRECT = assuming_proofs (fun () -> DEC_GATE_RULE false 4);;
