(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake128_squeeze_blocks_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_stream_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

let MLDSA_UNIFORM_SCALAR_INITIAL_SHAKE  = assuming_proofs (fun () ->
  let exec=MLDSA_SIGNING_EXEC "mldsa_poly_uniform_initial_shake" (0x7228,0x726c) in
  let ctx=`word_add base (word 336):int32` and buf=`word_add base (word 544):int32` and top=`word_add base (word 320):int32` in
  let pc=`pc:num` and msg=`M:num` and src=`src:int32` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;WORD_SUB_0;ADD_CLAUSES;
    WORD_RULE `word_sub (word_add base (word 320)) (word 320):int32=base`;
    WORD_RULE `word_sub (word_add base (word 320)) (word 32):int32=word_add base (word 288)`;
    WORD_RULE `word_sub (word_add base (word 320)) (word 16):int32=word_add base (word 304)`] in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let jump off=RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral off,`off:num`] `word(pc+off):int32`) in
  let call lab args=MLDSA_SPONGE_CALL_TAC ~simps:(KECCAK_READ_STATE::VAL_WORD_0::ar) exec lab args in
  let ev=`read events s` and ra=`read RA s` in
  prove
   (`!mf ea el ev. memset_full_contract mf ea el ev ==>
     !sp src pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
       ALL (nonoverlapping (word_sub sp (word 320),1384)) [src,34;word pc,libmldsa_size;ea,el] ==>
     ?delta. !e M mc rb. M<2 EXP 272 ==> ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(rb:int32))) /\
            read PC s=word(pc+0x7228) /\ read SP s=sp /\ read S2 s=src /\ read(memory :> bytes(src,34)) s=M /\
            read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=word(pc+0x726c) /\ read S5 s=word_add sp (word 224) /\
            read(memory :> wbytes(word_add sp (word 16))) s=keccak_squeeze 5 (mld_keccak_absorb_once 168 31 34 M) /\
            read(memory :> bytes32(word_add sp (word 216))) s=word 168 /\
            read(memory :> bytes(word_add sp (word 224),840)) s=mldsa_rv32_uniform_blocks M 0 5 /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 320),1384;src,34;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el] [word_sub sp (word 320),1384])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S5] ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 320),1384)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(witness "init" o MATCH_MP(SPEC_ALL MLDSA_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
    witness "absorb" MLDSA_SHAKE128_ABSORB_SHORT_IMAGE_FULL THEN
    witness "finish" MLDSA_NATIVE_SHAKE128_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    WORD_FORALL_OFFSET_TAC 320 THEN MAP_EVERY X_GEN_TAC [`base:int32`;src;pc] THEN
    REWRITE_TAC(ar@[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE ar(SPECL[buf;ctx;pc;top;`word(pc+0x726c):int32`] MLDSA_SHAKE128_SQUEEZE840)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
       ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness "squeeze")] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN jump (layout "mldsa_shake128_init") 3 THEN
    call "init" [ev;ctx;pc;`mc:int32`;`rb:int32`;top;ra] 4 THEN
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)(REWRITE_RULE ar(SPECL[`s4:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (5--8) THEN jump (layout "mldsa_shake128_absorb") 9 THEN
    call "absorb" ([ev;ctx;src;`word 0:1600 word`;`0`;`34`;msg;pc]@imports@[top;ra]) 10 THEN
    let short=MATCH_MP(REWRITE_RULE[ARITH_RULE `0+34<168`;ARITH_RULE `8*34=272`;ADD_CLAUSES]
         (SPECL[`168`;`0`;`34`;msg;`word 0:1600 word`] MLDSA_RV32_ABSORB_SHORT)) (ASSUME `M<2 EXP 272`) in
    let pos=REWRITE_RULE[SND](AP_TERM `SND:1600 word#num->num` short) in
    RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
    RV32_IMAGE_STEPS_TAC exec [11;12] THEN jump (layout "mldsa_shake128_finalize") 13 THEN
    call "finish" ([ev;ctx;`FST(mld_keccak_absorb 168 (word 0) 0 34 M)`;`34`;pc]@imports@[top;ra]) 14 THEN
    let fin=MATCH_MP(REWRITE_RULE[ARITH_RULE `34+2<=168`;ARITH_RULE `31<128`;ARITH_RULE `8*34=272`]
         (SPECL[`168`;`31`;`34`;msg] MLD_KECCAK_ABSORB_ONCE_SHORT)) (ASSUME `M<2 EXP 272`) in
    RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[pos] fin]) THEN
    RV32_IMAGE_STEPS_TAC exec (15--19) THEN jump (layout "mldsa_shake128_squeeze") 20 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s20:riscvstate` THEN
    REMOVE_THEN "squeeze" (MP_TAC o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[KECCAK_READ_STATE;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o
      SPECL([`read events s20`;`mld_keccak_absorb_once 168 31 34 M`]@imports)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s21" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(KECCAK_READ_STATE::mldsa_rv32_uniform_blocks::CONJUNCT1 keccak_squeeze::ar) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
