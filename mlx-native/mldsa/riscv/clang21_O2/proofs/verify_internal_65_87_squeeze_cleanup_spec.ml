(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_hash_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_squeeze32_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

needs "mldsa/lib/mldsa_native_fips204_sample.ml";;

let MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES_STMT =
 `!a s xs len. len<=136 /\
    read(memory :> bytes(a,len)) s =
      val(keccak_f1600(mld_shake256_state (LENGTH xs) (num_of_bytelist xs))) MOD 2 EXP (8*len)
    ==> !j. j<len ==> read(memory :> bytes8(word_add a (word j))) s = shake256 xs j`;;

let MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES = assume_spec MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES_STMT;;

(* S1 holds the squeezed bytes at the compare entry. The other input is
   the signature's challenge, 64 bytes above the squeeze destination. *)
let mldsa_verify_internal_squeeze_clear name entry finish ctxoff dstoff rows_len len squeeze =
  let num = mk_small_numeral in
  let at = vsubst [num entry,`entry:num`;num finish,`finish:num`;
                   num ctxoff,`ctxoff:num`;num dstoff,`dstoff:num`;num (dstoff+64),`sigoff:num`;
                   num rows_len,`rows_len:num`;num (64+rows_len),`total:num`;num len,`len:num`] in
  let ctx = at `word_add sp (word ctxoff):int32` and dst = at `word_add sp (word dstoff):int32` in
  let padded = at `mld_shake256_state total (num_of_bytelist mu + 2 EXP 512 * num_of_bytelist rows)` in
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  prove(at
   `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 mf /\ aligned 16 sp /\
      ALLPAIRS nonoverlapping [word_add sp (word ctxoff),208;word_add sp (word dstoff),len;
                               word_sub sp (word 320),320] [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e mu rows c (cp:int32) (rb:int32). LENGTH mu=64 /\ LENGTH rows=rows_len ==>
     ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val cp) (val mf) (val rb)) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\
           read(memory :> wbytes(word_add sp (word ctxoff))) s =
             mld_shake256_state total (num_of_bytelist mu + 2 EXP 512 * num_of_bytelist rows) /\
           read(memory :> bytes32(word_add (word_add sp (word ctxoff)) (word 200))) s = word 136 /\
           (!i. i<len ==> read(memory :> bytes8(word_add (word_add sp (word sigoff)) (word i))) s = c i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+finish) /\ read SP s = sp /\ read S1 s = word_add sp (word dstoff) /\
           (!i. i<len ==> read(memory :> bytes8(word_add (word_add sp (word sigoff)) (word i))) s = c i) /\
           (!i. i<len ==> read(memory :> bytes8(word_add (word_add sp (word dstoff)) (word i))) s =
                          shake256 (APPEND mu rows) i) /\
           read(memory :> bytes(word_add sp (word ctxoff),208)) s = 0 /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sp (word dstoff),len;word_add sp (word ctxoff),208;
             word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word dstoff),len;word_add sp (word ctxoff),208;word_sub sp (word 320),320])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word dstoff),len);
                  memory :> bytes(word_add sp (word ctxoff),208);memory :> bytes(word_sub sp (word 320),320)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [dst;ctx;`pc:num`;`sp:int32`;
                vsubst [num (entry+0x30),`r:num`] `word(pc+r):int32`] squeeze) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness "squeeze")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  RV32_IMAGE_STEPS_TAC exec (1--11) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_squeeze):int32` 12 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s12:riscvstate` THEN
  USE_THEN "squeeze" (fun th -> FIRST_ASSUM(fun h ->
    if is_eq(concl h) && lhs(concl h) = `read events s12` then
      MP_TAC(REWRITE_RULE[h] (SPECL [`read events s12`;padded;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`] th))
    else failwith "squeeze events")) THEN
  REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s13" THEN
  RV32_IMAGE_STEPS_TAC exec (14--17) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_release):int32` 18 THEN
  MLDSA_SPONGE_CALL_TAC exec "release" [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;`read RA s`] 19 THEN
  RV32_IMAGE_STEPS_TAC exec (20--25) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 26 THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] 27 THEN
  MP_TAC(SPECL [`s27:riscvstate`;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [dst;`s27:riscvstate`;`APPEND (mu:byte list) rows`;num len] MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;NUM_OF_BYTELIST_APPEND;ARITH_RULE (at `64+rows_len=total`);
    ARITH_RULE (at `len<=136`);ARITH_RULE (mk_eq(at `8*len`,num (8*len)));
    ARITH_RULE `8*64=512`;ARITH_RULE `256 EXP 64 = 2 EXP 512`] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_SQUEEZE_CLEAR  = assuming_proofs (fun () ->
  mldsa_verify_internal_squeeze_clear "verify_internal_65_squeeze_clear"
    0xf87c 0xf8dc 0x9be0 0x9820 768 48 (mldsa_shake256_squeeze_partial 48));;

let MLDSA_VERIFY_INTERNAL_87_SQUEEZE_CLEAR  = assuming_proofs (fun () ->
  mldsa_verify_internal_squeeze_clear "verify_internal_87_squeeze_clear"
    0x14188 0x141e8 0x10ce0 0x10820 1024 64 MLDSA_SHAKE256_SQUEEZE64);;
