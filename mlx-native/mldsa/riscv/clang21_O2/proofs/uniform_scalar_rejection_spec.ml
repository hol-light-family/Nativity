(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_scalar_loop_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_initial_loop_spec.ml";;

let MLDSA_UNIFORM_SCALAR_REJECTION  = assuming_proofs (fun () ->
  let exec=MLDSA_SIGNING_EXEC "mldsa_uniform_scalar_rejection" (0x726c,0x735c) in
  let pc=`pc:num` and a=`a:int32` and sp=`sp:int32` and m=`M:num` in
  let buf=`word_add sp (word 224):int32` and b=`mldsa_rv32_uniform_blocks M 0 5` in
  let k=`mld_poly_uniform_nblocks(mld_shake128_stream 34 M)` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES] in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE ar o
    REWRITE_RULE[mldsa_uniform_scalar_state;mldsa_uniform_scalar_frame;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] in
  let active=`LENGTH(old:int32 list)<256` in
  let run again =
    (if again then MP_TAC(SPECL[sp;pc;a;m] MLDSA_UNIFORM_SCALAR_LOOP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(X_CHOOSE_THEN `loop:(32 address_uarch_event)list` (LABEL_TAC "loop"))]
     else SUBGOAL_THEN(mk_eq(k,`0`)) ASSUME_TAC THENL
      [MP_TAC(SPECL[m;`0`] MLDSA_UNIFORM_LANE_ACTIVE) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC]) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--7) THEN
    MP_TAC(norm(SPECL[`read events s7`;pc;a;buf;b] MLDSA_UNIFORM_SCALAR_INITIAL_BUFFER)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s8" THEN
    RV32_IMAGE_STEPS_TAC exec (9--(if again then 15 else 10)) THEN
    (if again then RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s15:riscvstate` THEN
       REMOVE_THEN "loop" (MP_TAC o norm o SPECL[`read events s15`;`cp:num`;`ms:num`;`rb:num`]) THEN
       ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s16" else ALL_TAC) THEN
    SUBGOAL_THEN `mldsa_rv32_uniform_words M (mld_poly_uniform_nblocks(mld_shake128_stream 34 M))=list_of_seq (mld_poly_uniform M) 256` MP_TAC THENL
     [REWRITE_TAC[mldsa_rv32_uniform_words;mld_poly_uniform] THEN MATCH_MP_TAC MLDSA_UNIFORM_STREAM_DONE THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;LENGTH_LIST_OF_SEQ;ARITH_RULE `4*256=1024`])) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove
   (`!sp pc a M. mldsa_uniform_scalar_layout sp a pc /\ mld_rej_uniform_terminates(mld_shake128_stream 34 M) ==>
    ?delta. !e cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=word(pc+0x726c) /\ read SP s=sp /\ read S1 s=a /\ read S5 s=word_add sp (word 224) /\
           read(memory :> wbytes(word_add sp (word 16))) s=keccak_squeeze 5 (mld_keccak_absorb_once 168 31 34 M) /\
           read(memory :> bytes32(word_add sp (word 216))) s=word 168 /\
           read(memory :> bytes(word_add sp (word 224),840)) s=mldsa_rv32_uniform_blocks M 0 5 /\ read events s=e)
      (\s. read PC s=word(pc+0x735c) /\ read(memory :> bytes(a,1024)) s=num_of_wordlist(list_of_seq(mld_poly_uniform M) 256) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 320),1384;word_add sp (word 224),840;word(pc + rodata_mld_KeccakF_RoundConstants),192]
               [word_sub sp (word 320),1384;a,1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3;S4;S5;S6;S7;S8;S9] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 320),1384);memory :> bytes(a,1024)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[mldsa_uniform_scalar_layout;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]
             (ASSUME `mldsa_uniform_scalar_layout sp a pc`)) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 4 (word pc:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    ABBREV_TAC `old=mldsa_rv32_uniform_words M 0` THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF](SPEC m MLDSA_UNIFORM_INITIAL_MODEL)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL[m;`0`] MLDSA_UNIFORM_WORDS_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word(LENGTH(old:int32 list)):int32)=LENGTH old` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASSUME_TAC(ARITH_RULE `255<LENGTH(old:int32 list) <=> ~(LENGTH old<256)`) THEN
    ASM_CASES_TAC active THENL [run true;run false]));;
