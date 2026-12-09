(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

(* The instruction count differs when loading the key length.
   The sponge calls use the same interfaces. *)
let mldsa_verify_internal_hash_pk name entry exit offset length
    absorb squeeze squeeze_return =
  let exec = MLDSA_SIGNING_EXEC name (entry,exit) in
  let num = mk_small_numeral in
  let inst = vsubst [num entry,`start:num`;num exit,`finish:num`;
                     num offset,`off:num`;num length,`nbytes:num`] in
  let at n = vsubst [num n,`addr:num`] `word(pc+addr):int32` in
  let state n = mk_var("s" ^ string_of_int n,`:riscvstate`) in
  let squeeze_events = vsubst [state squeeze,`s:riscvstate`] `read events s` in
  prove (inst `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_add sp (word 0x820),208;word_add sp (word off),64;
                               word_sub sp (word 320),320]
                              [pk,nbytes;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e pubkey cp rb. LENGTH pubkey=nbytes ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ read S2 s = pk /\ read S8 s = word 0 /\
          read(memory :> bytes(pk,nbytes)) s = num_of_bytelist pubkey /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\ read SP s = sp /\
          read S8 s = word_add sp (word 0x820) /\ read S9 s = word_add sp (word off) /\
          read(memory :> bytes(word_add sp (word off),64)) s = num_of_bytelist(mldsa_h pubkey 64) /\
          read(memory :> bytes(word_add sp (word 0x820),208)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [pk,nbytes;word_add sp (word 0x820),208;word_add sp (word off),64;
             word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x820),208;word_add sp (word off),64;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S8;S9] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x820),208);memory :> bytes(word_add sp (word off),64);
                 memory :> bytes(word_sub sp (word 320),320)])`,
  let ctx = `word_add sp (word 0x820):int32` and dst = inst `word_add sp (word off):int32` in
  let hash = inst `mld_shake256_state nbytes (num_of_bytelist pubkey)` in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let jump target n = RV32_JALR_STEP_TAC exec target n in
  let call name args n = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0] exec name args n in
  let resolved = [`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let imports = `pc:num`::(resolved @ [`sp:int32`;`read RA s`]) in
  let clear_args = [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`read RA s`] in
  let pos = REWRITE_RULE[ARITH_RULE (mk_eq(inst `nbytes MOD 136`, num (length mod 136)))]
    (SPEC (num length) MLDSA_SHAKE256_ABSORB_POSITION) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "init" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [dst;ctx;`pc:num`;`sp:int32`;at squeeze_return] MLDSA_SHAKE256_SQUEEZE64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness "squeeze")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL ([`s0:riscvstate`;`pc:num`] @ resolved)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  RV32_IMAGE_STEPS_TAC exec (1--6) THEN jump `word(pc + mldsa_shake256_init):int32` 7 THEN call "init" clear_args 8 THEN
  MP_TAC(SPECL [`s8:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (9--(absorb-1)) THEN jump `word(pc + mldsa_shake256_absorb):int32` absorb THEN
  call "absorb" ([`read events s`;ctx;`pk:int32`;`word 0:1600 word`;`0`;num length;
                  `num_of_bytelist pubkey`] @ imports) (absorb+1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
  RV32_IMAGE_STEPS_TAC exec ((absorb+2)--(absorb+4)) THEN jump `word(pc + mldsa_shake256_finalize):int32` (absorb+5) THEN
  call "finalize" ([`read events s`;ctx;inst `FST(mld_keccak_absorb 136 (word 0) 0 nbytes (num_of_bytelist pubkey))`;
                    num (length mod 136)] @ imports) (absorb+6) THEN
  RV32_IMAGE_STEPS_TAC exec ((absorb+7)--(squeeze-1)) THEN jump `word(pc + mldsa_shake256_squeeze):int32` squeeze THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state squeeze) THEN
  USE_THEN "squeeze" (fun th -> FIRST_ASSUM (fun h ->
    if is_eq(concl h) && lhs(concl h) = squeeze_events then
      MP_TAC(REWRITE_RULE[h] (SPECL ([squeeze_events;hash] @ resolved) th))
    else failwith "squeeze event suffix")) THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE;mld_shake256_state;pos] THEN
  RISCV_BIGSTEP_TAC exec (name_of(state (squeeze+1))) THEN
  MP_TAC(SPEC `pubkey:byte list` MLDSA_SIGNING_HASH64) THEN ASM_REWRITE_TAC[mld_shake256_state;pos] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC exec ((squeeze+2)--(squeeze+4)) THEN jump `word(pc + mldsa_shake256_release):int32` (squeeze+5) THEN call "release" clear_args (squeeze+6) THEN
  RV32_IMAGE_STEPS_TAC exec ((squeeze+7)--(squeeze+11)) THEN jump `word(pc + plt_memset):int32` (squeeze+12) THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] (squeeze+13) THEN
  MP_TAC(SPECL [state (squeeze+13);ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 0):int32 = word_add (word_sub sp (word 320)) (word 320)`;
    WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_shake256_state;pos] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_HASH_PK  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_pk "verify_internal_65_pk_hash"
    0xf5a4 0xf65c 0x8020 1952 14 31 0xf634);;

let MLDSA_VERIFY_INTERNAL_87_HASH_PK  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_pk "verify_internal_87_pk_hash"
    0x13eb0 0x13f6c 0x108e0 2592 15 32 0x13f44);;
