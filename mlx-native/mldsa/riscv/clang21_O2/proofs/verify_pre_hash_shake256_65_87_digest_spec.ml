(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_layout.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

(* The verifier's prologue saves RA and S0--S4, aligns its local SP to 32
   bytes, and prepares the SHAKE256 arguments. Stop at the callee entry. *)
let verify_shake256_prologue cfg exec =
  let term = verify_shake256_term cfg in
  prove
 ((term `!pc sp ra sig ctx ctxlen msg mlen pk (mc:int32) (mf:int32) (mr:int32).
      aligned 4096 (word pc:int32) /\
      pc + 94028 <= 2 EXP 32 /\
      aligned 16 sp /\
      nonoverlapping (word_sub sp (word 448),448) (word pc,libmldsa_size)
      ==> !e:(32 address_uarch_event)list old_s0:int32 old_s1:int32
             old_s2:int32 old_s3:int32 old_s4:int32.
        ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+vh_entry) /\ read SP s = sp /\ read RA s = ra /\
               C_ARGUMENTS [sig;msg;word mlen;ctx;word ctxlen;pk] s /\
               read S0 s = old_s0 /\ read S1 s = old_s1 /\
               read S2 s = old_s2 /\ read S3 s = old_s3 /\ read S4 s = old_s4 /\
               read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc + mldsa_shake256) /\
               read SP s = word_and (word_sub sp (word 448)) (word 0xffffffe0) /\
               read RA s = word(pc+vh_digest_return) /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               read A0 s = word_and (word_sub sp (word 448)) (word 0xffffffe0) /\
               read A1 s = word 64 /\ read A2 s = msg /\ read A3 s = word mlen /\
               read (memory :> bytes32(word_sub sp (word 4))) s = ra /\
               read (memory :> bytes32(word_sub sp (word 8))) s = old_s0 /\
               read (memory :> bytes32(word_sub sp (word 12))) s = old_s1 /\
               read (memory :> bytes32(word_sub sp (word 16))) s = old_s2 /\
               read (memory :> bytes32(word_sub sp (word 20))) s = old_s3 /\
               read (memory :> bytes32(word_sub sp (word 24))) s = old_s4 /\
               read events s = APPEND
                 [EventJump(word(pc+vh_digest_jump),word(pc + mldsa_shake256),T);
                  EventStore(word_sub sp (word 24),4);
                  EventStore(word_sub sp (word 20),4);
                  EventStore(word_sub sp (word 16),4);
                  EventStore(word_sub sp (word 12),4);
                  EventStore(word_sub sp (word 8),4);
                  EventStore(word_sub sp (word 4),4)] e)
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4] ,,
           MAYCHANGE [memory :> bytes(word_sub sp (word 448),448)])`),
  let load1_length = RISCV_SEGMENT_LENGTH_RULE rv32im_mldsa_multilevel_O2_load1 in
  X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 448 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  let stack_slots = map (fun n -> BITBLAST_RULE (vsubst
    [mk_small_numeral n,`n:num`;mk_small_numeral(448-n),`offset:num`]
    `word_sub (word_add bottom (word 448)) (word n):int32 =
     word_add bottom (word offset)`)) [448;4;8;12;16;20;24] in
  REWRITE_TAC(WORD_ADD_0::stack_slots) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (bottom:int32,448)
      (word(pc + load1),LENGTH rv32im_mldsa_multilevel_O2_load1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[load1_length] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
                         `val(mf:int32)`;`val(mr:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
    ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BITBLAST_RULE
    `word_add (word_add bottom (word 448)) (word 4294966848):int32 =
     bottom`]) THEN
  RV32_IMAGE_STEPS_TAC exec (2--18) THEN
  RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256):int32` 19 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s19:riscvstate` THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[APPEND; GSYM WORD_ADD; WORD_SUB; GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* SHAKE absorbs the original message and returns its first 64 output bytes
   at the verifier's aligned SP. The context and its length survive the call
   in S4 and S3. The caller's return address survives in its spill slot. *)
let verify_shake256_digest cfg exec prologue =
  let term = verify_shake256_term cfg in
  prove
 ((term `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp ra sig msg mlen ctx ctxlen pk (mc:int32) (mr:int32).
    let localsp = word_and (word_sub sp (word 448)) (word 0xffffffe0) in
    let scratch = word_sub localsp (word 560) in
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mf /\ mlen < 2 EXP 32 /\
    ALLPAIRS nonoverlapping [word_sub sp (word 448),448;localsp,64;scratch,560]
                            [word pc,libmldsa_size;msg,mlen;ea,el]
    ==> ?delta. !e m old_s0 old_s1 old_s2 old_s3 old_s4. LENGTH m = mlen ==>
    ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+vh_entry) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word mlen;ctx;word ctxlen;pk] s /\
           read S0 s = old_s0 /\ read S1 s = old_s1 /\ read S2 s = old_s2 /\
           read S3 s = old_s3 /\ read S4 s = old_s4 /\
           read(memory :> bytes(msg,mlen)) s = num_of_bytelist m /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+vh_digest_return) /\ read SP s = localsp /\
           read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
           read S3 s = word ctxlen /\ read S4 s = ctx /\
           read(memory :> bytes32(word_sub sp (word 4))) s = ra /\
           read(memory :> bytes32(word_sub sp (word 8))) s = old_s0 /\
           read(memory :> bytes32(word_sub sp (word 12))) s = old_s1 /\
           read(memory :> bytes32(word_sub sp (word 16))) s = old_s2 /\
           read(memory :> bytes32(word_sub sp (word 20))) s = old_s3 /\
           read(memory :> bytes32(word_sub sp (word 24))) s = old_s4 /\
           read(memory :> bytes(localsp,64)) s = num_of_bytelist(mldsa_h m 64) /\
           read(memory :> bytes(msg,mlen)) s = num_of_bytelist m /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [localsp,64;msg,mlen;scratch,560;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
             [localsp,64;scratch,560;word_sub sp (word 24),24])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 448),448);
                  memory :> bytes(localsp,64);memory :> bytes(scratch,560)])`),
  let pc = `pc:num` and imports = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let addr off = if off = 0 then `bottom:int32` else
    vsubst[mk_small_numeral off,`off:num`] `word_add bottom (word off):int32` in
  let subtract off n = WORD_RULE(vsubst
    [addr off,`sp:int32`;mk_small_numeral n,`n:num`;addr(off-n),`p:int32`]
    `word_sub sp (word n):int32 = p`) in
  let slots = map (subtract 1024) [448;4;8;12;16;20;24] in
  let saved = map (fun i -> mk_var("old_s" ^ string_of_int i,`:int32`)) (0--4) in
  let layout rules =
    ASM_REWRITE_TAC (rules @ [ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH]) THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let run off =
    let localsp = addr off in
    let rules = subtract off 560 :: slots in
    RULE_ASSUM_TAC(REWRITE_RULE rules) THEN ASM_REWRITE_TAC rules THEN
    let code = rhs(concl(REWRITE_CONV[fst exec]
      `(word(pc + load1):int32,LENGTH rv32im_mldsa_multilevel_O2_load1)`)) in
    MAP_EVERY (fun (a,n) ->
      SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [mk_pair(a,mk_small_numeral n);code])
        ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])
      [addr 576,448;localsp,64;addr(off-560),560] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `list_of_seq (mld_shake256_byte mlen (num_of_bytelist m)) 64 = mldsa_h m 64`
     ASSUME_TAC THENL
     [MP_TAC(SPEC `m:byte list` MLDSA_SIGNING_SHAKE256_BYTES) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL ([`s0:riscvstate`;pc] @ imports)
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    MP_TAC(SPECL [pc;addr 1024;`ra:int32`;`sig:int32`;`ctx:int32`;`ctxlen:num`;
                  `msg:int32`;`mlen:num`;`pk:int32`;`mc:int32`;`mf:int32`;`mr:int32`]
      prologue) THEN
    ANTS_TAC THENL [layout rules;DISCH_THEN(MP_TAC o SPECL (`e:(32 address_uarch_event)list`::saved))] THEN
    ASM_REWRITE_TAC (rules @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RISCV_BIGSTEP_TAC exec "s1" THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    USE_THEN "hash" (MP_TAC o SPECL
      [`read events (s1:riscvstate)`;localsp;`64`;`msg:int32`;`mlen:num`;`num_of_bytelist m`;
       pc;hd imports;last imports;localsp;(term `word(pc+vh_digest_return):int32`)]) THEN
    ANTS_TAC THENL [layout rules;ALL_TAC] THEN
    ASM_REWRITE_TAC (rules @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
      MESON[] `(?d. P d /\ d = f /\ Q d) <=> P f /\ Q f`]) THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hash = MATCH_MP (SPEC_ALL MLDSA_SHAKE256_SHORT_OUTPUT_IMAGE_FULL) th in
    X_CHOOSE_THEN (mk_var("trace",type_of(fst(dest_exists(concl hash))))) (LABEL_TAC "hash") hash) THEN
  X_GEN_TAC pc THEN WORD_FORALL_OFFSET_TAC 1024 THEN X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC (slots @ [LET_DEF;LET_END_DEF;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC (addr 224) MLDSA_UNIFORM_LOCAL_SP) THEN ANTS_TAC THENL
   [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(DISJ_CASES_THEN(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq)) THENL
   [run 576;run 560]);;

let verify_shake256_digest_proof cfg =
  let exec = MLDSA_SIGNING_EXEC ("verify_pre_hash_shake256_" ^ string_of_int cfg.level ^ "_digest") (cfg.entry,cfg.entry+0x4c) in
  let prologue = verify_shake256_prologue cfg exec in
  verify_shake256_digest cfg exec prologue;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_DIGEST_CALL  = assuming_proofs (fun () ->
  verify_shake256_digest_proof verify_shake256_65);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_DIGEST_CALL  = assuming_proofs (fun () ->
  verify_shake256_digest_proof verify_shake256_87);;
