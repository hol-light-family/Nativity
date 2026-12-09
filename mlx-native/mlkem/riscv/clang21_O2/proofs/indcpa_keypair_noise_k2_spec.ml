(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_frame_spec.ml";;

(* The seed staging area at sp+2592 becomes the error vector. The
   fourth nonce travels in the stack argument at sp. *)
let RV32_INDCPA_NOISE_K2_FULL_STMT =
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
  ?f. !e sp sd pc mr.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 32 sp /\ aligned 4 mf /\ aligned 4 mc /\ LENGTH sd = 32 /\
    ~(word_add sp (word 3104) = word 0) /\
    ALL (nonoverlapping (word_sub sp (word 2912),8704)) [word pc,libmlkem_size;ea,el]
    ==> ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
          read PC s = word(pc+0x89bc) /\ read SP s = sp /\ read S3 s = word_add sp (word 5760) /\
          read(memory :> bytes(word_add sp (word 5760),32)) s = num_of_bytelist sd /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x8a18) /\ read S9 s = word_add sp (word 2592) /\
          read S10 s = word_add sp (word 544) /\
          (!j i. j < 4 /\ i < 256 ==>
            let p = word_add sp (word(if j < 2 then 544+512*j else 2592+512*(j-2))) in
            let v = ival(read(memory :> bytes16(word_add p (word(2*i)))) s) in
            (v == coeff i (mlkem_cbd 3 (mlkem_prf 3 sd (word j)))) (mod &3329) /\ abs v <= &3) /\
          (?es. read events s = APPEND es e /\ es = f sp pc /\
           memaccess_inbounds es
            [word_sub sp (word 2912),2912;sp,4;word_add sp (word 544),1024;word_add sp (word 2592),1024;
             word_add sp (word 5760),32;word(pc+got_memset),4;word(pc+got_memcpy),4;
             word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el]
            [word_sub sp (word 2912),2912;sp,4;word_add sp (word 544),1024;word_add sp (word 2592),1024]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S9;S10] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 2912),2912);memory :> bytes(sp,4);
                 memory :> bytes(word_add sp (word 544),1024);memory :> bytes(word_add sp (word 2592),1024)])`;;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let RV32_INDCPA_NOISE_K2_RULE ?(functional=false) ?(safe=false) noise =
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_keypair_derand" in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0; WORD_ZX_WORD] THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let out = `\j. word_add sp (word(if j < 2 then 544+512*j else 2592+512*(j-2))):int32` in
  let stmt = RV32_INDCPA_NOISE_K2_FULL_STMT in
  prove((if safe then dec_safe_stmt stmt [] (filter (fun x -> not(is_forall x))) else rv32_keypair_block_stmt functional stmt),
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      bind "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
      bind "wipe" (MATCH_MP(SPEC_ALL (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) (CONJUNCT1 lib))) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 6 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s6:riscvstate` THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN normal THEN
    RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @ [`pc:num`;`read A0 s`;`word 0:int32`;
                                      `read A2 s`;`read RA s`]) 7 THEN
    RV32_IMAGE_STEPS_TAC exec (8--23) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem512_poly_getnoise_eta1_4x):int32` 24 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s24:riscvstate` THEN normal THEN
    REMOVE_THEN "noise" (MP_TAC o RV32_KEYPAIR_BLOCK_SPEC `s24:riscvstate` [out;`word_add sp (word 5760):int32`;`sd:byte list`;
                                      `word:num->int32`;`pc:num`;`mr:num`;`sp:int32`;`read RA s24`]) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;RV32_FORALL_FOUR;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC norm THEN ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC exec "s25" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`i:num`]) THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `j < 4 ==> j < 4294967296`];
      W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_NOISE_K2_FULL = assuming_proofs (fun () -> RV32_INDCPA_NOISE_K2_RULE
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
