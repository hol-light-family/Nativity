(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_spec.ml";;

(* All three callees use the same 98-instruction schedule. The immediate
   seed length, initial coefficient index and PC-relative calls vary. *)
let mldsa_sign_challenge_layout entry tau seedlen =
  let n=mk_small_numeral in
  vsubst [n tau,`challenge_tau:num`;n seedlen,`challenge_seedlen:num`;
          n (256-tau),`challenge_start:num`;
          n (entry+0x0),`sample_entry:num`;
          n (entry+0x3c),`init_pc:num`;
          n (entry+0x84),`zero_pc:num`;
          n (entry+0xb4),`probe_pc:num`;
          n (entry+0xc0),`accept_branch:num`;
          n (entry+0xc4),`loop_pc:num`;
          n (entry+0xdc),`refill_return:num`;
          n (entry+0xe4),`accept_pc:num`;
          n (entry+0x120),`loop_branch:num`;
          n (entry+0x124),`cleanup_pc:num`];;

let mldsa_sign_challenge_probe at exec = prove
 ((at `!pc e buf pos limit candidate.
    pos<136 /\ limit<256
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+probe_pc) /\ read A0 s = word pos /\
          read S2 s = buf /\ read S6 s = word limit /\
          read(memory :> bytes8(word_add buf (word pos))) s = candidate /\
          read events s = e)
     (\s. read PC s = word(pc+(if val candidate<=limit then accept_pc else loop_pc)) /\
          read A0 s = word(pos+1) /\ read A1 s = word_zx candidate /\
          read events s = APPEND
          [EventJump(word(pc+accept_branch),word(pc+(if val candidate<=limit then accept_pc else loop_pc)),
                     (val candidate<=limit)); EventLoad(word_add buf (word pos),1)] e)
     (MAYCHANGE [PC;A0;A1] ,, MAYCHANGE [events])`),
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD;VAL_WORD;DIMINDEX_32;APPEND] THEN
  ASM_SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH;MOD_LT;
    ARITH_RULE `limit<256 ==> limit<2 EXP 32`;NOT_LT;GE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV);;

let mldsa_sign_challenge_available at exec = prove
 ((at `!pc e pos. pos<136
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+loop_pc) /\ read A0 s = word pos /\
          read S3 s = word 136 /\ read events s = e)
     (\s. read PC s = word(pc+probe_pc) /\
          read events s = APPEND [EventJump(word(pc+loop_pc),word(pc+probe_pc),T)] e)
     (MAYCHANGE [PC] ,, MAYCHANGE [events])`),
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_32;APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `pos<136 ==> pos<4294967296`]);;

let mldsa_sign_challenge_accept at exec = prove
 ((at `!pc e poly candidate limit lo hi old untouched.
    aligned 4 poly /\ candidate<=limit /\ limit<256 /\
    nonoverlapping (poly,1024) (word(pc + load1),load1_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+accept_pc) /\ read A1 s = word candidate /\
          read S1 s = poly /\ read S5 s = lo /\ read S4 s = hi /\
          read S6 s = word limit /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read(memory :> bytes32(word_add poly (word(4*candidate)))) s = old /\
          (!i. i<256 /\ ~(i=candidate) /\ ~(i=limit) ==>
               read(memory :> bytes32(word_add poly (word(4*i)))) s = untouched i) /\
          read events s = e)
     (\s. read PC s = word(pc+(if limit+1=256 then cleanup_pc else loop_pc)) /\
          read S6 s = word(limit+1) /\
          word_join (read S4 s) (read S5 s) =
             (word_ushr (word_join hi lo) 1:int64) /\
          read(memory :> bytes32(word_add poly (word(4*candidate)))) s =
             (if bit 0 lo then word_neg(word 1) else word 1) /\
          (~(candidate=limit) ==>
           read(memory :> bytes32(word_add poly (word(4*limit)))) s = old) /\
          (!i. i<256 /\ ~(i=candidate) /\ ~(i=limit) ==>
               read(memory :> bytes32(word_add poly (word(4*i)))) s = untouched i) /\
          read events s = APPEND
           [EventJump(word(pc+loop_branch),word(pc+(if limit+1=256 then cleanup_pc else loop_pc)),
                      ~(limit+1=256));
            EventStore(word_add poly (word(4*candidate)),4);
            EventStore(word_add poly (word(4*limit)),4);
            EventLoad(word_add poly (word(4*candidate)),4)] e)
     (MAYCHANGE [PC;A1;A2;A3;A4;S4;S5;S6] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32(word_add poly (word(4*candidate)));
                 memory :> bytes32(word_add poly (word(4*limit)))])`),
  let norm = [WORD_SHL_WORD;ARITH_RULE `2 EXP 2 = 4`;GSYM WORD_ADD] in
  let last = prove
   (`!limit. limit<256 ==> (((word(limit+1):int32)=word 256) <=> limit+1=256)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;
      ARITH_RULE `limit<256 ==> limit+1<4294967296`]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `aligned 4 (word_add poly (word(4*candidate)):int32) /\
    aligned 4 (word_add poly (word(4*limit)):int32)`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN
    ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `candidate=limit \/
     nonoverlapping (word_add poly (word(4*candidate)):int32,4)
                    (word_add poly (word(4*limit)),4)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `candidate:num=limit` THEN ASM_REWRITE_TAC[] THEN
    NONOVERLAPPING_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
  RV32_IMAGE_STEPS_TAC exec (3--5) THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
  RV32_IMAGE_STEPS_TAC exec (6--16) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC(norm @ [MLDSA44_CHALLENGE_SIGN_WORDS;APPEND;last]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV);;

let mldsa_sign_challenge_refill at exec = prove
 ((at `!pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ nonoverlapping (word_sub sp (word 320),680) (word pc,libmldsa_size)
    ==> ?delta. !e (state:1600 word) cp ms rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc+loop_pc) /\ read SP s = sp /\
          read A0 s = word 136 /\ read S3 s = word 136 /\
          read(memory :> wbytes(word_add sp (word 16))) s = state /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read events s = e)
     (\s. read PC s = word(pc+probe_pc) /\ read A0 s = word 0 /\
          read(memory :> wbytes(word_add sp (word 16))) s = keccak_f1600 state /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s =
            val(keccak_f1600 state) MOD 2 EXP 1088 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 320),320;word_add sp (word 16),204;
             word_add sp (word 224),136;word(pc + rodata_mld_KeccakF_RoundConstants),192]
            [word_sub sp (word 320),320;word_add sp (word 16),204;word_add sp (word 224),136])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_sub sp (word 320),320);memory :> bytes(word_add sp (word 16),204);
        memory :> bytes(word_add sp (word 224),136)])`),
  let addr = [WORD_RULE `word_add (word_add sp (word 16)) (word 200):int32 = word_add sp (word 216)`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add sp (word 224):int32`;`word_add sp (word 16):int32`;
     `pc:num`;`sp:int32`;(at `word(pc+refill_return):int32`)] MLDSA_SHAKE256_SQUEEZE136) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN `call:(32 address_uarch_event)list` (LABEL_TAC "squeeze"))] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_squeeze):int32` 6 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s6:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let lhs = `read events (s6:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th)) = lhs) then failwith "events";
    REMOVE_THEN "squeeze" (MP_TAC o REWRITE_RULE (th::addr) o SPECL
      [lhs;`state:1600 word`;`cp:num`;`ms:num`;`rb:num`])) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  RISCV_BIGSTEP_TAC exec "s7" THEN RV32_IMAGE_STEPS_TAC exec (8--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_sign_challenge_entry at exec = prove
 ((at `!pc incoming poly seed ra e
     saved0 saved1 saved2 saved3 saved4 saved5 saved6 saved7 saved8.
    aligned 16 incoming /\ nonoverlapping (word_sub incoming (word 416),416) (word(pc + load1),load1_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+sample_entry) /\ read SP s = incoming /\ read RA s = ra /\
          C_ARGUMENTS [poly;seed] s /\ read events s = e /\
          read S0 s = saved0 /\ read S1 s = saved1 /\ read S2 s = saved2 /\
          read S3 s = saved3 /\ read S4 s = saved4 /\ read S5 s = saved5 /\
          read S6 s = saved6 /\ read S7 s = saved7 /\ read S8 s = saved8)
     (\s. read PC s = word(pc+init_pc) /\ read SP s = word_and (word_sub incoming (word 416)) (word 4294967264) /\
          read S0 s = incoming /\ read S1 s = poly /\ read S2 s = seed /\
          read(memory :> bytes32(word_sub incoming (word 4))) s = ra /\
          read(memory :> bytes32(word_sub incoming (word 8))) s = saved0 /\
          read(memory :> bytes32(word_sub incoming (word 12))) s = saved1 /\
          read(memory :> bytes32(word_sub incoming (word 16))) s = saved2 /\
          read(memory :> bytes32(word_sub incoming (word 20))) s = saved3 /\
          read(memory :> bytes32(word_sub incoming (word 24))) s = saved4 /\
          read(memory :> bytes32(word_sub incoming (word 28))) s = saved5 /\
          read(memory :> bytes32(word_sub incoming (word 32))) s = saved6 /\
          read(memory :> bytes32(word_sub incoming (word 36))) s = saved7 /\
          read(memory :> bytes32(word_sub incoming (word 40))) s = saved8 /\
          read events s = APPEND
            (MAP (\i. EventStore(word_sub incoming (word(4+4*i)),4)) [9;8;7;6;5;4;3;2;1;0]) e)
     (MAYCHANGE [PC;SP;S0;S1;S2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub incoming (word 40),40)])`),
  let norm = map (fun i -> WORD_RULE (vsubst[mk_small_numeral (4+4*i),`offset:num`;
       mk_small_numeral(412-4*i),`disp:num`]
       `word_sub (word_add base (word 416)) (word offset):int32 =
         word_add base (word disp)`)) (0--9) in
  GEN_TAC THEN WORD_FORALL_OFFSET_TAC 416 THEN X_GEN_TAC `base:int32` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC(norm @ [C_ARGUMENTS;WORD_RULE
    `word_sub (word_add base (word 416)) (word 416):int32 = base`]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC(norm @ [WORD_SUB;WORD_AND_MASK_WORD;APPEND;MAP]) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC norm);;

let mldsa_sign_challenge_first_block at exec = prove
 ((at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp seed (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALL (nonoverlapping (word_sub sp (word 320),680)) [seed,challenge_seedlen;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e challenge.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+init_pc) /\ read SP s = sp /\ read S2 s = seed /\
          read(memory :> bytes(seed,challenge_seedlen)) s = challenge /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+zero_pc) /\ read S2 s = word_add sp (word 224) /\ read S3 s = word 136 /\
          read(memory :> wbytes(word_add sp (word 16))) s = keccak_f1600(mld_shake256_state challenge_seedlen challenge) /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s =
            num_of_bytelist(list_of_seq (mld_shake256_byte challenge_seedlen challenge) 136) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [seed,challenge_seedlen;word_sub sp (word 320),320;word_sub sp (word 16),16;sp,0;
             word_add sp (word 16),204;word_add sp (word 224),136;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_sub sp (word 320),320;word_sub sp (word 16),16;sp,0;
             word_add sp (word 16),204;word_add sp (word 224),136])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 320),320);
                 memory :> bytes(word_sub sp (word 16),16);memory :> bytes(sp,0);
                 memory :> bytes(word_add sp (word 16),204);memory :> bytes(word_add sp (word 224),136)])`),
  let ctx = `word_add sp (word 16):int32` and buf = `word_add sp (word 224):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let ctxpos = WORD_RULE `word_add (word_add sp (word 16)) (word 200):int32 = word_add sp (word 216)` in
  let sponge = (at `FST(mld_keccak_absorb 136 (word 0) 0 challenge_seedlen challenge)`) in
  let jump va n = RV32_JALR_STEP_TAC exec
    (vsubst[mk_small_numeral va,`va:num`] `word(pc+va):int32`) n in
  let witness name th =
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC name o REWRITE_RULE
        [WORD_SUB_0;MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`]) th in
  let call = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;ctxpos] exec in
  let output = REWRITE_RULE[ARITH_RULE `8*136=1088`]
   (MP (SPECL [(at `challenge_seedlen:num`);`challenge:num`;`136`] MLDSA_SHAKE256_FIRST_OUTPUT)
       (ARITH_RULE `136<=136`)) in
  REPEAT GEN_TAC THEN DISCH_THEN
    (witness "init" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [buf;ctx;`pc:num`;`sp:int32`;(at `word(pc+zero_pc):int32`)] MLDSA_SHAKE256_SQUEEZE136) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness "block")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN jump (layout "mldsa_shake256_init") 3 THEN
  call "init" [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;`sp:int32`;`read RA s`] 4 THEN
  MP_TAC(SPECL [`s4:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ctxpos]) THEN
  RV32_IMAGE_STEPS_TAC exec (5--8) THEN jump (layout "mldsa_shake256_absorb") 9 THEN
  call "absorb" ([`read events s`;ctx;`seed:int32`;`word 0:1600 word`;`0`;(at `challenge_seedlen:num`);`challenge:num`;`pc:num`] @
    imports @ [`sp:int32`;`read RA s`]) 10 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SHAKE256_ABSORB_POSITION;ARITH_RULE (at `challenge_seedlen MOD 136 = challenge_seedlen`)]) THEN
  RV32_IMAGE_STEPS_TAC exec [11;12] THEN jump (layout "mldsa_shake256_finalize") 13 THEN
  call "finalize" ([`read events s`;ctx;sponge;(at `challenge_seedlen:num`);`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) 14 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONV_RULE(DEPTH_CONV NUM_RED_CONV) (SPEC (at `challenge_seedlen:num`) MLD_CHALLENGE_STATE)]) THEN
  RV32_IMAGE_STEPS_TAC exec (15--20) THEN jump (layout "mldsa_shake256_squeeze") 21 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s21:riscvstate` THEN
  FIRST_ASSUM(fun th ->
    let old = `read events (s21:riscvstate)` in
    if not(is_eq(concl th) && fst(dest_eq(concl th))=old) then failwith "events";
    REMOVE_THEN "block" (MP_TAC o REWRITE_RULE[th;ctxpos] o SPECL
      ([old;(at `mld_shake256_state challenge_seedlen challenge`)] @ imports))) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
  RISCV_BIGSTEP_TAC exec "s22" THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[output] THEN
  REPEAT CONJ_TAC THEN
  (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC));;

let mldsa_sign_challenge_zero at exec = prove
 ((at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp poly (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 mf /\ aligned 16 sp /\
    ALL (nonoverlapping (poly,1024)) [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e lo hi.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+zero_pc) /\ read SP s = sp /\ read S1 s = poly /\
          read(memory :> bytes32(word_add sp (word 224))) s = lo /\
          read(memory :> bytes32(word_add sp (word 228))) s = hi /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+loop_pc) /\ read A0 s = word 8 /\
          read S6 s = word challenge_start /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read S5 s = lo /\ read S4 s = hi /\
          read(memory :> bytes(poly,1024)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sp (word 224),8;poly,1024;word(pc + got_memset),4;ea,el]
                                   [poly,1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6;S7;S8] ,,
      MAYCHANGE [memory :> bytes(poly,1024)])`),
  REPEAT GEN_TAC THEN DISCH_THEN(fun ext ->
    let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext in
    X_CHOOSE_THEN (mk_var("fill",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "fill") th) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 7 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s7:riscvstate` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;`poly:int32`;
    `word 0:int32`;`word 1024:int32`;`read RA s`] 8 THEN
  MP_TAC(SPECL [`s8:riscvstate`;`poly:int32`;`1024`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN RV32_IMAGE_STEPS_TAC exec (9--13) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_sign_challenge_return at exec = prove
 ((at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp incoming ra (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ aligned 16 incoming /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub sp (word 16),392))
        [word_sub incoming (word 40),40;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e saved.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+cleanup_pc) /\ read SP s = sp /\ read S0 s = incoming /\
          read(memory :> bytes32(word_sub incoming (word 4))) s = ra /\
          (!i. i<9 ==> read(memory :> bytes32(word_sub incoming (word(8+4*i)))) s = saved i) /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read SP s = incoming /\
          read S0 s = saved 0 /\ read S1 s = saved 1 /\ read S2 s = saved 2 /\
          read S3 s = saved 3 /\ read S4 s = saved 4 /\ read S5 s = saved 5 /\
          read S6 s = saved 6 /\ read S7 s = saved 7 /\ read S8 s = saved 8 /\
          read(memory :> bytes(word_add sp (word 16),208)) s = 0 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = 0 /\
          read(memory :> bytes32(word_add sp (word 368))) s = word 0 /\
          read(memory :> bytes32(word_add sp (word 372))) s = word 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 16),16;word_add sp (word 16),208;word_add sp (word 224),136;
             word_add sp (word 368),4;word_add sp (word 372),4;word_sub incoming (word 40),40;
             word(pc + got_memset),4;ea,el]
            [word_sub sp (word 16),16;word_add sp (word 16),208;word_add sp (word 224),136;
             word_add sp (word 368),4;word_add sp (word 372),4])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_add sp (word 16),208);
                 memory :> bytes(word_add sp (word 224),136)] ,,
      MAYCHANGE [memory :> bytes32(word_add sp (word 368));memory :> bytes32(word_add sp (word 372))])`),
  let ctx = `word_add sp (word 16):int32` and buf = `word_add sp (word 224):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC name o REWRITE_RULE
       [MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`]) th in
  let norm = map (fun offset ->
     let rule = WORD_RULE (vsubst[mk_small_numeral offset,`offset:num`]
       `word_sub incoming (word offset):int32 = word_add incoming (word_neg(word offset))`) in
     SYM(CONV_RULE(RAND_CONV(RAND_CONV WORD_REDUCE_CONV)) rule))
     (map (fun index -> 4+4*index) (0--9)) in
  let frame_offsets = map (fun index -> WORD_RULE
     (vsubst[mk_small_numeral (4+4*index),`offset:num`;mk_small_numeral(36-4*index),`disp:num`]
      `word_sub incoming (word offset):int32 = word_add (word_sub incoming (word 40)) (word disp)`))
     (0--8) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun ext ->
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_release):int32` 3 THEN
  MLDSA_SPONGE_CALL_TAC exec "release" [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;
    `sp:int32`;`read RA s`] 4 THEN
  MP_TAC(SPECL [`s4:riscvstate`;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (5--9) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 10 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s10:riscvstate` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;buf;
    `word 0:int32`;`word 136:int32`;`read RA s`] 11 THEN
  MP_TAC(SPECL [`s11:riscvstate`;buf;`136`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (12--15) THEN
  MAP_EVERY (fun i ->
   let addr = lhs(concl(el i norm)) in
   let value = if i=0 then `ra:int32` else mk_comb(`saved:num->int32`,mk_small_numeral(i-1)) in
   SUBGOAL_THEN (vsubst[addr,`addr:int32`;value,`value:int32`]
    `read(memory :> bytes32 addr) (s15:riscvstate) = value`) ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[el i norm] THEN
     (if i=0 then ASM_REWRITE_TAC[] else
      FIRST_ASSUM(fun th -> ACCEPT_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (SPEC (mk_small_numeral(i-1)) th))));
     ALL_TAC]) (0--9) THEN
  RV32_IMAGE_STEPS_TAC exec (16--27) THEN
  RULE_ASSUM_TAC(REWRITE_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;
    MAP_EVERY SUBST1_TAC frame_offsets THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
