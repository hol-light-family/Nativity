(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_seeds_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k2_spec.ml";;

(* Stage all four inputs in the local frame, then call the image's
   rejection sampler. Its trace can depend on rho and its four tags. *)
let RV32_ENC_MATRIX_K2_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
  ?f. !e sp rho pc mc mr.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 32 sp /\ aligned 4 mf /\ LENGTH rho = 32 /\
    (!i j. i < 2 /\ j < 2 ==> mlkem_samplentt_terminates(APPEND rho [word j;word i])) /\
    ALL (nonoverlapping (word_sub sp (word 3328),11584)) [word pc,libmlkem_size; ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+0x8de0) /\ read SP s = sp /\
           read S5 s = word_add sp (word 8252) /\ read S7 s = word_add sp (word 5180) /\
           read(memory :> bytes(word_add sp (word 8224),32)) s = num_of_bytelist rho /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+0x8f1c) /\
           read S3 s = word_add sp (word 7200) /\ read S8 s = word 1 /\
           read S7 s = word_add sp (word 6176) /\ read S6 s = word_add sp (word 5152) /\
           (!j i. j < 4 /\ i < 256 ==>
             ival(read(memory :> bytes16(word_add (word_add sp (word(6176+512*j))) (word(2*i)))) s) =
             mlkem_sample_ntt (APPEND rho [word(j DIV 2);word(j MOD 2)]) i) /\
           (?es. read events s = APPEND es e /\ es = f sp rho pc /\ memaccess_inbounds es
             [word_add sp (word 8224),32; word_add sp (word 5152),226; word_add sp (word 6176),2048;
              word_sub sp (word 3328),3328; ea,el; word(pc+got_memset),4; word(pc+rodata_mlk_KeccakF_RoundConstants),192]
             [word_add sp (word 5152),226; word_add sp (word 6176),2048; word_sub sp (word 3328),3328]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S6;S7;S8;S9;S10;S11] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 5152),226); memory :> bytes(word_add sp (word 6176),2048);
                  memory :> bytes(word_sub sp (word 3328),3328)])`;;

let RV32_ENC_MATRIX_K2_FULL_PROOF () =
  let out = `\j. word_add sp (word(6176+512*j)):int32`
  and inp = `\j. APPEND (rho:byte list) [word(j DIV 2);word(j MOD 2)]` in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_enc" in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let stmt = RV32_ENC_MATRIX_K2_FULL_STMT in
  let open_trace name th = X_CHOOSE_THEN
    (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let trace = vsubst[out,`out:num->int32`;inp,`inp:num->byte list`]
    `APPEND (rej (out 0:int32) (out 1) (out 2) (out 3) (word_add sp (word 5152):int32)
                 (inp 0:byte list) (inp 1) (inp 2) (inp 3) pc sp (word(pc+0x8f1c):int32))
            (stage sp pc):(32 address_uarch_event)list` in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      open_trace "rej" (MATCH_MP (SPEC_ALL MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL) th)) THEN
    open_trace "stage" RV32_ENC_MATRIX_SEEDS_K2 THEN
    EXISTS_TAC(list_mk_abs([`sp:int32`;`rho:byte list`;`pc:num`],trace)) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
                       MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    ABBREV_TAC `r = read(memory :> bytes256(word_add sp (word 8224))) s0` THEN
    SUBGOAL_THEN `val(r:int256) = num_of_bytelist rho` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE]; ALL_TAC] THEN
    RV32_RANDOM_CALL_TAC exec "stage" [`read events s`;`sp:int32`;`r:int256`;`pc:num`] 1 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    MAP_EVERY (fun j ->
      let a = vsubst[mk_small_numeral(5152+64*j),`off:num`] `word_add sp (word off):int32` in
      let th = CONV_RULE norm (SPECL[a;`rho:byte list`;mk_small_numeral(2*(j mod 2)+j/2);`s1:riscvstate`] RV32_MATRIX_SEED_K2) in
      MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--3) THEN
    USE_THEN "rej" (MP_TAC o SPECL[`read events s1`;out;`word_add sp (word 5152):int32`;inp;
                                   `pc:num`;`mc:num`;`mr:num`;`sp:int32`;`word(pc+0x8f1c):int32`]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; MAP; APPEND; RV32_FORALL_FOUR; ALL; PAIRWISE; ALLPAIRS;
                NONOVERLAPPING_CLAUSES] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32 = 4294967296`); LENGTH_APPEND; LENGTH] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REPEAT CONJ_TAC THEN FIRST
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC; NONOVERLAPPING_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC norm THEN RISCV_BIGSTEP_TAC exec "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
      CONV_TAC norm THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let RV32_ENC_MATRIX_K2_FULL = assuming_proofs RV32_ENC_MATRIX_K2_FULL_PROOF;;
