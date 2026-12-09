(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_blocks_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Clang unrolls the first, possibly partial, input block. The remaining
   iterations have an immediate count and zero offset. Both code paths
   return from the permutation at their own loop guard. *)
let mldsa_rv32_absorb_block_events = new_definition
 `mldsa_rv32_absorb_block_events fx perm xorcall permcall rate (ctx:int32) (src:int32) pos pc sp :(32 address_uarch_event)list =
   APPEND (perm ctx pc (word_sub sp (word 288):int32) (word(pc+permcall+4):int32))
    (CONS (EventJump(word(pc+permcall),word(pc + mldsa_keccakf1600_permute),T))
     (APPEND (fx ctx src pos (rate-pos) pc (word(pc+xorcall+4):int32))
             [EventJump(word(pc+xorcall),word(pc + mldsa_keccakf1600_xor_bytes),T)]))`;;

let mldsa_rv32_shake_absorb_block rate entry first =
  let number = mk_small_numeral in
  let offset = if first then 60 else 112 in
  let start = entry+offset in
  let xorcall = start+20 and permcall = start+40 in
  let pos = if first then `pos:num` else `0` in
  let take = if first then vsubst[number rate,`r:num`] `r-pos:num` else number rate in
  let regs = if first then vsubst [take,`take:num`]
     `\s:riscvstate. read S3 s = word pos /\ read S4 s = word take` else `\s:riscvstate. T` in
  let bind = vsubst[number start,`start:num`;number(permcall+4),`stop:num`;
     number rate,`r:num`;pos,`p:num`;take,`take:num`;
     regs,`REGS:riscvstate->bool`] in
  let normalize t = rhs(concl((REWRITE_CONV[ADD_CLAUSES;SUB_0;MULT_CLAUSES;EXP] THENC
                              DEPTH_CONV NUM_ADD_CONV) t)) in
  let body = normalize(bind
   `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 ctx /\ p<=r /\ take<=len /\ len<2 EXP 32 /\
     nonoverlapping (ctx,200) (word_sub stackpointer (word 288),288) /\
     ALLPAIRS nonoverlapping [ctx,200;word_sub stackpointer (word 288),288] [src,len;word pc,libmldsa_size]
     ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+start) /\ read SP s = stackpointer /\ read S0 s = word len /\
            read S1 s = ctx /\ read S2 s = src /\ REGS s /\
            read(memory :> wbytes ctx) s = (S:1600 word) /\ read(memory :> bytes(src,len)) s = M /\ read events s = e)
       (\s. read PC s = word(pc+stop) /\ read S0 s = word(len-take) /\ read S2 s = word_add src (word take) /\
            read(memory :> wbytes ctx) s =
              keccak_f1600(word_xor S (word(2 EXP (8*p)*(M MOD 2 EXP (8*take))))) /\
            read(memory :> bytes(word_add src (word take),len-take)) s = M DIV 2 EXP (8*take) /\
            (?e2. read events s = APPEND e2 e /\ e2 = trace ctx src p pc stackpointer /\
                  memaccess_inbounds e2 [ctx,200;src,len;word_sub stackpointer (word 288),288;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                        [ctx,200;word_sub stackpointer (word 288),288]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S0;S2] ,,
        MAYCHANGE [memory :> bytes(ctx,200);memory :> bytes(word_sub stackpointer (word 288),288)])`) in
  let args = [`e:(32 address_uarch_event)list`;`ctx:int32`;`src:int32`;`S:1600 word`] @
    (if first then [pos] else []) @ [`len:num`;`M:num`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] in
  let trace = find (fun v -> name_of v = "trace") (frees body) in
  let stmt = mk_exists(trace,list_mk_forall(args @ [`stackpointer:int32`],body)) in
  let grab name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_absorb_" ^ string_of_int rate ^ (if first then "_first" else "_repeat")) (start,permcall+4) in
  let part tm = normalize(bind tm) in
  let input = part `M MOD 2 EXP (8*take)` in
  let state = part `word_xor (S:1600 word) (word(2 EXP (8*p)*(M MOD 2 EXP (8*take))))` in
  prove(stmt,
    grab "fx" MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    grab "perm" MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let f n = find (fun v -> name_of v = n) (frees(concl(assoc n asl))) in
       EXISTS_TAC(list_mk_icomb "mldsa_rv32_absorb_block_events" [f "fx";f "perm";number xorcall;number permcall;number rate])) THEN
    MAP_EVERY X_GEN_TAC args THEN WORD_FORALL_OFFSET_TAC 288 THEN X_GEN_TAC `sp:int32` THEN
    REWRITE_TAC[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;
                WORD_RULE `word_sub (word_add sp (word 288)) (word 288):int32 = sp`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (part `p+take<=200`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (part `word_sub (word len) (word take):int32 = word(len-take)`)
     (fun th -> ASSUME_TAC th THEN ASSUME_TAC(CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV)
       (REWRITE_RULE[WORD_RULE `word_sub a b:int32 = word_add a (word_neg b)`] th))) THENL
     [GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    MP_TAC(SPECL [`s0:riscvstate`;`src:int32`;`len:num`;take;`M:num`] MLDSA_RV32_ABSORB_PREFIX_TAIL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_xor_bytes):int32` 6 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;EXP] exec "fx"
     [`read events s`;`ctx:int32`;`src:int32`;pos;take;`S:1600 word`;input;`pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] 7 THEN
    RV32_IMAGE_STEPS_TAC exec (8--11) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_permute):int32` 12 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "perm"
     [`read events s`;`ctx:int32`;state;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`read SP s`;`read RA s`] 13 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add sp (word 288)) (word 288):int32 = sp`]) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[mldsa_rv32_absorb_block_events;LET_DEF;LET_END_DEF;SUB_0;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      WORD_RULE `word_sub (word_add sp (word 288)) (word 288):int32 = sp`;
      GSYM ADD_ASSOC;APPEND;GSYM APPEND_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SHAKE256_ABSORB_FIRST_BLOCK  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb_block 136 (layout "mldsa_shake256_absorb") true);;

let MLDSA_SHAKE256_ABSORB_REPEAT_BLOCK  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb_block 136 (layout "mldsa_shake256_absorb") false);;

let MLDSA_SHAKE128_ABSORB_FIRST_BLOCK  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb_block 168 (layout "mldsa_shake128_absorb") true);;

let MLDSA_SHAKE128_ABSORB_REPEAT_BLOCK  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb_block 168 (layout "mldsa_shake128_absorb") false);;
