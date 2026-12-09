(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_values_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;

let RV32_ENC_MATRIX_K2_CORRECT_PROOF () =
  let out = `\j. word_add sp (word(6176+512*j)):int32`
  and inp = `\j. APPEND (rho:byte list) [word(j DIV 2);word(j MOD 2)]` in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_enc" in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let stmt = dec_correct_stmt RV32_ENC_MATRIX_K2_FULL_STMT in
  let open_trace name th = X_CHOOSE_THEN
    (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      LABEL_TAC "rej" (MATCH_MP (SPEC_ALL MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT) th)) THEN
    open_trace "stage" RV32_ENC_MATRIX_SEEDS_K2 THEN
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
    USE_THEN "rej" (MP_TAC o SPECL[out;`word_add sp (word 5152):int32`;inp;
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
    CONV_TAC norm THEN RISCV_BIGSTEP_TAC exec "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let RV32_ENC_MATRIX_K2_CORRECT = assuming_proofs RV32_ENC_MATRIX_K2_CORRECT_PROOF;;

let RV32_ENC_MATRIX_K3_CORRECT_STMT =
 dec_correct_stmt(concl RV32_ENC_MATRIX_K3_FULL);;

let RV32_ENC_MATRIX_K3_CORRECT = assume_spec RV32_ENC_MATRIX_K3_CORRECT_STMT;;

let RV32_ENC_MATRIX_K4_CORRECT_PROOF () =
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem1024_indcpa_enc" in
  let norm = RV32_KEYPAIR_LOCAL_NORM in let ptr n = vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let bind lab th = X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let split = MESON[] `(!j i. j<4 /\ i<256 ==> P j i) <=> (!j. j<4 ==> !i. i<256 ==> P j i)` in
  let call row j =
    let s = st j and r = mk_small_numeral row in
    let inp = vsubst[r,`r:num`] `\j. APPEND (rho:byte list) [word r;word j]`
    and out = vsubst[mk_small_numeral(10784+2048*row),`off:num`] `\j. word_add sp (word(off+512*j)):int32` in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    MAP_EVERY (fun i ->
      MP_TAC(CONV_RULE norm (SPECL[ptr(8736+64*i);`rho:byte list`;mk_small_numeral i;r;s] RV32_GEN_MATRIX_INPUT)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--3) THEN
    REMOVE_THEN "rej" (fun th -> MP_TAC(SPECL[out;ptr 8736;inp;
                                      `pc:num`;`mc:num`;`mr:num`;`sp:int32`;mk_comb(`read RA`,s)] th) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;split;MAP;APPEND;RV32_FORALL_FOUR;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      CONV_TAC norm THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC norm THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
      ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
      RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+1)) THEN LABEL_TAC "rej" th) in
  let jump first site row =
    RV32_IMAGE_STEPS_TAC exec (first--(site-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_rej_uniform_x4):int32` site THEN call row site in
  let row_values r =
    let pred = vsubst[mk_small_numeral(10784+2048*r),`off:num`;mk_small_numeral r,`r:num`]
      `\n j i. read(memory :> bytes16(word_add sp (word(off+2*n)))) (s75:riscvstate) =
              iword(mlkem_sample_ntt(APPEND rho [word r;word j]) i)` in
    let ft = CONV_RULE norm (SPECL[`4`;pred] RV32_KEYPAIR_FLATTEN) in
    MATCH_MP_TAC ft THEN REWRITE_TAC[split;RV32_FORALL_FOUR] THEN CONV_TAC norm THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IWORD_IVAL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[LEFT_ADD_DISTRIB;GSYM ADD_ASSOC] THEN CONV_TAC norm THEN ASM_SIMP_TAC[] in
  prove(dec_correct_stmt RV32_ENC_MATRIX_K4_FULL_STMT,REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
     LABEL_TAC "rej" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT) lib)) THEN
    bind "stage" RV32_ENC_MATRIX_SEEDS_K4 THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    ABBREV_TAC `rr = read(memory :> bytes256(word_add sp (word 18976))) s0` THEN
    SUBGOAL_THEN `val(rr:int256) = num_of_bytelist rho` ASSUME_TAC THENL
     [EXPAND_TAC "rr" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE];ALL_TAC] THEN
    RV32_RANDOM_CALL_TAC exec "stage" [`read events s`;`sp:int32`;`rr:int256`;`pc:num`] 1 THEN
    call 0 1 THEN jump 3 22 1 THEN jump 24 48 2 THEN jump 50 74 3 THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[RV32_FORALL_FOUR] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST (map row_values (0--3) @ [MONOTONE_MAYCHANGE_TAC]));;

let RV32_ENC_MATRIX_K4_CORRECT = assuming_proofs RV32_ENC_MATRIX_K4_CORRECT_PROOF;;

let RV32_ENC_MATRIX_K2_FLAT_CORRECT = assuming_proofs (fun () -> rv32_enc_matrix_k2_flat_rule RV32_ENC_MATRIX_K2_CORRECT);;
