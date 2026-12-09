(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_short_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_hash.ml";;

(* Absorb the 64-byte mu and the packed W1 rows in order. At level 87
   the transcript fills eight rate blocks exactly, so padding starts at
   position zero. At level 65 the last block contains 16 input bytes. *)
let mldsa_verify_internal_hash_finalize name entry finish mu_offset rows_offset
    ctx_offset rows_len =
  let num = mk_small_numeral in
  let total = 64 + rows_len in
  let inst = vsubst [num entry,`entry:num`;num finish,`finish:num`;
                     num mu_offset,`mu_offset:num`;num rows_offset,`rows_offset:num`;
                     num ctx_offset,`ctx_offset:num`;num rows_len,`rows_len:num`;
                     num total,`total:num`] in
  let ctx = inst `word_add sp (word ctx_offset):int32`
  and mu_addr = inst `word_add sp (word mu_offset):int32`
  and rows_addr = inst `word_add sp (word rows_offset):int32` in
  let append_rows = REWRITE_RULE
    [ARITH_RULE `8*64=512`;ARITH_RULE `64 MOD 136=64`;
     ARITH_RULE (inst `64+rows_len=total`)]
    (SPECL [`64`;num rows_len;`mu:num`;`rows:num`] MLD_SHAKE256_ABSORB_APPEND) in
  prove (inst `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_add sp (word ctx_offset),204;word_sub sp (word 320),320]
                              [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e mu rows cp rb.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
          read PC s = word(pc+entry) /\ read SP s = sp /\
          read(memory :> bytes(word_add sp (word mu_offset),64)) s = mu /\
          read(memory :> bytes(word_add sp (word rows_offset),rows_len)) s = rows /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\ read SP s = sp /\ read S2 s = word_add sp (word ctx_offset) /\
          read(memory :> wbytes(word_add sp (word ctx_offset))) s =
            mld_shake256_state total (mu + 2 EXP 512 * rows) /\
          read(memory :> bytes32(word_add (word_add sp (word ctx_offset)) (word 200))) s = word 136 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word mu_offset),64;word_add sp (word rows_offset),rows_len;word_add sp (word ctx_offset),204;
             word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word ctx_offset),204;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word ctx_offset),204);memory :> bytes(word_sub sp (word 320),320)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let jump target n = RV32_JALR_STEP_TAC exec target n in
  let call name args n = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0] exec name args n in
  let imports = [`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`;`sp:int32`;`read RA s`] in
  let A = `FST(mld_keccak_absorb 136 (word 0) 0 64 mu)` and
      B = inst `FST(mld_keccak_absorb 136 (word 0) 0 total (mu+2 EXP 512 * rows))` in
  let pos = REWRITE_RULE[ARITH_RULE `64 MOD 136=64`] (SPEC `64` MLDSA_SHAKE256_ABSORB_POSITION)
  and last = REWRITE_RULE[ARITH_RULE (mk_eq(inst `total MOD 136`,num (total mod 136)))]
    (SPEC (num total) MLDSA_SHAKE256_ABSORB_POSITION) in
  REPEAT GEN_TAC THEN DISCH_THEN(witness "init" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `mu < 2 EXP 512` (fun h -> LABEL_TAC "append" (MATCH_MP append_rows h)) THENL
   [MP_TAC(ISPECL [mu_addr;`64`;`read memory (s0:riscvstate)`] READ_BYTES_BOUND) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*64=512`]; ALL_TAC] THEN
  SUBGOAL_THEN (inst `aligned 4 (word_add sp (word ctx_offset):int32)`) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--7) THEN jump `word(pc + mldsa_shake256_init):int32` 8 THEN
  call "init" [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`read RA s`] 9 THEN
  MP_TAC(SPECL [`s9:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RV32_IMAGE_STEPS_TAC exec (10--17) THEN jump `word(pc + mldsa_shake256_absorb):int32` 18 THEN
  call "absorb" ([`read events s`;ctx;mu_addr;`word 0:1600 word`;
                  `0`;`64`;`mu:num`] @ imports) 19 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
  RV32_IMAGE_STEPS_TAC exec (20--27) THEN jump `word(pc + mldsa_shake256_absorb):int32` 28 THEN
  call "absorb" ([`read events s`;ctx;rows_addr;A;`64`;num rows_len;`rows:num`] @ imports) 29 THEN
  USE_THEN "append" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;last])) THEN
  RV32_IMAGE_STEPS_TAC exec (30--33) THEN jump `word(pc + mldsa_shake256_finalize):int32` 34 THEN
  call "finalize" ([`read events s`;ctx;B;num (total mod 136)] @ imports) 35 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 0):int32 = word_add (word_sub sp (word 320)) (word 320)`;
    WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_shake256_state;last] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_HASH_FINALIZE  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_finalize "verify_internal_65_hash_finalize"
    0xf800 0xf87c 0x98a0 0x98e0 0x9be0 768);;

let MLDSA_VERIFY_INTERNAL_87_HASH_FINALIZE  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_finalize "verify_internal_87_hash_finalize"
    0x1410c 0x14188 0x108a0 0x108e0 0x10ce0 1024);;
