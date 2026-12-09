(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_squeeze680_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_SCALAR_SHAKE  = assuming_proofs (fun () ->
  let exec=MLDSA_SIGNING_EXEC "sign_gamma1_65_scalar_shake" (0xcc78,0xccb8) in
  let ctx=`word_add base (word 336):int32` and buf=`word_add base (word 640):int32` and top=`word_add base (word 320):int32` in
  let pc=`pc:num` and msg=`M:num` and src=`word_add base (word 544):int32` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;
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
     !sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
       ALL (nonoverlapping (word_sub sp (word 320),1320)) [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e M mc rb. M<2 EXP 528 ==> ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(rb:int32))) /\
            read PC s=word(pc+0xcc78) /\ read SP s=sp /\ read(memory :> bytes(word_add sp (word 224),66)) s=M /\
            read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=word(pc+0xccb8) /\
            read(memory :> wbytes(word_add sp (word 16))) s=keccak_squeeze 5 (mld_keccak_absorb_once 136 31 66 M) /\
            read(memory :> bytes32(word_add sp (word 216))) s=word 136 /\
            read(memory :> bytes(word_add sp (word 320),680)) s=mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5 /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 320),1320;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el] [word_sub sp (word 320),1320])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 320),1320)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(witness "init" o MATCH_MP(SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
    witness "absorb" MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL THEN
    witness "finish" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    WORD_FORALL_OFFSET_TAC 320 THEN MAP_EVERY X_GEN_TAC [`base:int32`;pc] THEN
    REWRITE_TAC(ar@[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE ar(SPECL[buf;ctx;pc;top;`word(pc+0xccb8):int32`] MLDSA_SHAKE256_SQUEEZE680)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
       ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness "squeeze")] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN jump (layout "mldsa_shake256_init") 3 THEN
    call "init" [ev;ctx;pc;`mc:int32`;`rb:int32`;top;ra] 4 THEN
    let normalize=CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE ar in
    RULE_ASSUM_TAC normalize THEN MP_TAC(normalize(SPECL[`s4:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (5--8) THEN jump (layout "mldsa_shake256_absorb") 9 THEN
    call "absorb" ([ev;ctx;src;`word 0:1600 word`;`0`;`66`;msg;pc]@imports@[top;ra]) 10 THEN
    let short=MATCH_MP(REWRITE_RULE[ARITH_RULE `0+66<136`;ARITH_RULE `8*66=528`;ADD_CLAUSES]
         (SPECL[`136`;`0`;`66`;msg;`word 0:1600 word`] MLDSA_RV32_ABSORB_SHORT)) (ASSUME `M<2 EXP 528`) in
    let pos=REWRITE_RULE[SND](AP_TERM `SND:1600 word#num->num` short) in
    RULE_ASSUM_TAC(REWRITE_RULE[pos]) THEN
    RV32_IMAGE_STEPS_TAC exec [11;12] THEN jump (layout "mldsa_shake256_finalize") 13 THEN
    call "finish" ([ev;ctx;`FST(mld_keccak_absorb 136 (word 0) 0 66 M)`;`66`;pc]@imports@[top;ra]) 14 THEN
    let fin=MATCH_MP(REWRITE_RULE[ARITH_RULE `66+2<=136`;ARITH_RULE `31<128`;ARITH_RULE `8*66=528`]
         (SPECL[`136`;`31`;`66`;msg] MLD_KECCAK_ABSORB_ONCE_SHORT)) (ASSUME `M<2 EXP 528`) in
    RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[pos] fin]) THEN
    RV32_IMAGE_STEPS_TAC exec (15--18) THEN jump (layout "mldsa_shake256_squeeze") 19 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s19:riscvstate` THEN
    REMOVE_THEN "squeeze" (MP_TAC o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[KECCAK_READ_STATE;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o
      SPECL([`read events s19`;`mld_keccak_absorb_once 136 31 66 M`]@imports)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s20" THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
      type_of(lhs(concl th)) = `:(32 address_uarch_event)list`))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0]) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(KECCAK_READ_STATE::CONJUNCT1 keccak_squeeze::ar) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST [MLDSA_SIGNING_TRACE_TAC;MONOTONE_MAYCHANGE_TAC THEN NO_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
