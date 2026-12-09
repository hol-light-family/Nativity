(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_stream_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake128_squeeze_blocks_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_pass_spec.ml";;

let mldsa_uniform_scalar_state = new_definition
 `mldsa_uniform_scalar_state sp a M i (s:riscvstate) <=>
    read SP s=sp /\ read S1 s=a /\ read S2 s=word_add sp (word 226) /\ read S3 s=word_add sp (word 225) /\
    read S4 s=word(LENGTH(mldsa_rv32_uniform_words M i)) /\ read S5 s=word 255 /\
    read S6 s=word_add sp (word 224) /\ read S7 s=word 8380416 /\ read S8 s=word 165 /\ read S9 s=word 256 /\
    read(memory :> wbytes(word_add sp (word 16))) s=keccak_squeeze (5+i) (mld_keccak_absorb_once 168 31 34 M) /\
    read(memory :> bytes32(word_add sp (word 216))) s=word 168 /\
    read(memory :> bytes(a,4*LENGTH(mldsa_rv32_uniform_words M i))) s=num_of_wordlist(mldsa_rv32_uniform_words M i)`;;

let mldsa_uniform_scalar_layout = new_definition
 `mldsa_uniform_scalar_layout (sp:int32) a pc <=>
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 a /\
    PAIRWISE nonoverlapping [word_sub sp (word 320),1384;a,1024;word pc,libmldsa_size]`;;

let mldsa_uniform_scalar_frame = new_definition
 `mldsa_uniform_scalar_frame (sp:int32) (a:int32) =
    MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4] ,,
    MAYCHANGE [memory :> bytes(word_sub sp (word 320),1384);memory :> bytes(a,1024)]`;;

let MLDSA_UNIFORM_SCALAR_REFILL  = assuming_proofs (fun () ->
  let exec=MLDSA_SIGNING_EXEC "mldsa_uniform_scalar_refill" (0x72f0,0x735c) in
  let ctx=`word_add base (word 336):int32` and buf=`word_add base (word 544):int32` and sp=`word_add base (word 320):int32` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES;
    WORD_RULE `word_sub (word_add base (word 320)) (word 320):int32=base`] in
  let simp th=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(REWRITE_RULE ar th) in
  let model=CONV_RULE(TOP_DEPTH_CONV let_CONV)(SPECL[`M:num`;`i:num`] MLDSA_UNIFORM_REFILL_MODEL) in
  let pc=`pc:num` and a=`a:int32` and count=`LENGTH(old:int32 list)` in
  let state=`keccak_squeeze (5+i) (mld_keccak_absorb_once 168 31 34 M)` in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let conditions=ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  prove
   (`!sp pc a M i. mldsa_uniform_scalar_layout sp a pc /\ LENGTH(mldsa_rv32_uniform_words M i)<256 ==>
     ?delta. !e cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=word(pc+0x72f4) /\ mldsa_uniform_scalar_state sp a M i s /\ read events s=e)
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=(if LENGTH(mldsa_rv32_uniform_words M (i+1))<256 then word(pc+0x72f4) else word(pc+0x735c)) /\
           mldsa_uniform_scalar_state sp a M (i+1) s /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [word_sub sp (word 320),1384;word(pc + rodata_mld_KeccakF_RoundConstants),192] [word_sub sp (word 320),1384;a,1024])
      (mldsa_uniform_scalar_frame sp a)`,
    WORD_FORALL_OFFSET_TAC 320 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mldsa_uniform_scalar_frame;mldsa_uniform_scalar_layout;mldsa_uniform_scalar_state;KECCAK_READ_STATE;
      MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REWRITE_TAC ar THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ABBREV_TAC `old=mldsa_rv32_uniform_words M i` THEN ABBREV_TAC `next=mldsa_rv32_uniform_words M (i+1)` THEN
    ABBREV_TAC `B=mldsa_rv32_uniform_blocks M (5+i) 1` THEN STRIP_TAC THEN
    MP_TAC model THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`M:num`;`i+1`] MLDSA_UNIFORM_WORDS_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `4*LENGTH(old:int32 list)<=1024 /\ 4*LENGTH old+4*(256-LENGTH old)<=1024` STRIP_ASSUME_TAC THENL
      [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping (a:int32,4*LENGTH(old:int32 list)) (word_add a (word(4*LENGTH old)),4*(256-LENGTH old))` ASSUME_TAC THENL
      [NONOVERLAPPING_TAC;ALL_TAC] THEN
    MP_TAC(simp(SPECL[buf;ctx;pc;sp;`word(pc+0x7308):int32`] MLDSA_SHAKE128_SQUEEZE168)) THEN
    ANTS_TAC THENL [conditions;DISCH_THEN(witness "squeeze")] THEN
    SUBGOAL_THEN `val(word(LENGTH(next:int32 list)):int32)=LENGTH next` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASSUME_TAC(ARITH_RULE `255<LENGTH(next:int32 list) <=> ~(LENGTH next<256)`) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake128_squeeze):int32` 5 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
    REMOVE_THEN "squeeze" (MP_TAC o simp o REWRITE_RULE[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] o
      SPECL[`read events s5`;state;`cp:num`;`ms:num`;`rb:num`]) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s6" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MLD_KECCAK_SQUEEZE_ADD;ARITH_RULE `1+(5+i)=5+(i+1)`;GSYM mldsa_rv32_uniform_blocks]) THEN
    RV32_IMAGE_STEPS_TAC exec [7] THEN
    MP_TAC(simp(SPECL[`read events s7`;pc;a;buf;count;`B:num`] MLDSA_UNIFORM_SCALAR_REFILL_BUFFER)) THEN
    ANTS_TAC THENL [conditions;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s8" THEN
    SUBGOAL_THEN `read(memory :> bytes(a,4*LENGTH(next:int32 list))) (s8:riscvstate)=num_of_wordlist next` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=`next:int32 list` && name_of(fst(strip_comb(lhs(concl th))))="APPEND"
        then SUBST1_TAC(SYM th) else failwith "words") THEN MATCH_MP_TAC MLDSA_UNIFORM_MEMORY_APPEND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [9] THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s9:riscvstate` THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[COND_SWAP] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
