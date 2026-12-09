(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_INDCPA_MATRIX_K3_RULE ?(functional=false) gen =
  let block stmt =
    let xs,post = strip_forall stmt in
    let imports = lhand(concl(SPECL xs gen)) in
    let post = if functional then rv32_wrapper_observation false post else post in
    list_mk_forall(xs,mk_imp(imports,post)) in
  prove
 (block `!(mf:int32) (mc:int32) (ea:int32) el ev.
   ?f. !e sp rho pc mr.
     aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 sp /\
     aligned 4 mf /\ aligned 4 mc /\ LENGTH rho=32 /\
     (!r j. r<3 /\ j<3 ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
     ALL (nonoverlapping (word_sub sp (word 3648),13760)) [word pc,libmlkem_size;ea,el] ==>
     ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+0xbd1c) /\ read SP s = sp /\
           read(memory :> bytes(word_add sp (word 10080),32)) s = num_of_bytelist rho /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+0xbd4c) /\ read S6 s = word_add sp (word 5408) /\
           (!r. r<3 ==> !i. i<768 ==> read(memory :> bytes16(word_add sp (word(5408+1536*r+2*i)))) s =
                                      rv32_keypair_mword rho r i) /\
           (?es. read events s = APPEND es e /\ es = f sp rho pc /\ memaccess_inbounds es
            [word_sub sp (word 3648),3648;word_add sp (word 5408),4608;word_add sp (word 10080),32;ea,el;
             word(pc+got_memset),4;word(pc+got_memcpy),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192]
            [word_sub sp (word 3648),3648;word_add sp (word 5408),4608]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S6] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 3648),3648);memory :> bytes(word_add sp (word 5408),4608)])`,
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem768_indcpa_keypair_derand" in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
     let t = MATCH_MP(SPEC_ALL gen) lib in
     RV32_KEYPAIR_BIND_BLOCK "gen" t) THEN
  RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                    MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--11) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem768_gen_matrix):int32` 12 THEN
  RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s12:riscvstate` THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
  REMOVE_THEN "gen" (MP_TAC o RV32_KEYPAIR_BLOCK_SPEC `s12:riscvstate` [`word_add sp (word 5408):int32`;`word_add sp (word 10080):int32`;
         `rho:byte list`;`word 0:int32`;`pc:num`;`mr:num`;`sp:int32`;`read RA s12`]) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
  RISCV_BIGSTEP_TAC exec "s13" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`r:num`;`i DIV 256`;`i MOD 256`] o check(free_in `mlkem_sample_ntt` o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `i<768 ==> i DIV 256<3 /\ i MOD 256<256`;rv32_keypair_mword;
                 ARITH_RULE `512*(3*r+i DIV 256)+2*(i MOD 256)=1536*r+2*i`;GSYM ADD_ASSOC] THEN MESON_TAC[IWORD_IVAL];
    RV32_KEYPAIR_LOCAL_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_MATRIX_K3_FULL = assuming_proofs (fun () -> RV32_INDCPA_MATRIX_K3_RULE
  MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
