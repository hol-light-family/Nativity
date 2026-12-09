(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_seeds_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;

let RV32_MATRIX_SEED_K4_STMT =
 `!a (rho:byte list) r j s:riscvstate. r<4 /\ j<4 /\ LENGTH rho=32 /\
    val(read(memory :> bytes256 a) s) = num_of_bytelist rho /\
    read(memory :> bytes16(word_add a (word 32))) s = word(j+256*r)
    ==> read(memory :> bytes(a,34)) s = num_of_bytelist(APPEND rho [word j;word r])`;;

let RV32_MATRIX_SEED_K4 = assume_spec RV32_MATRIX_SEED_K4_STMT;;

let RV32_INDCPA_MATRIX_K4_FULL_STMT =
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   ?f. !e sp rho pc mr.
     aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 sp /\ aligned 4 mf /\ LENGTH rho=32 /\
     (!r j. r<4 /\ j<4 ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
     ALL (nonoverlapping (word_sub sp (word 3328),18816)) [word pc,libmlkem_size;ea,el] ==>
     ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+0x3190) /\ read SP s = sp /\
           read S3 s = word_add sp (word 15392) /\ read S6 s = word_add sp (word 5180) /\
           read(memory :> bytes(word_add sp (word 15456),32)) s = num_of_bytelist rho /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+0x33e0) /\ read S3 s = word 2048 /\ read S9 s = word 7 /\ read S11 s = word 3 /\
           read S4 s = word_add sp (word 9248) /\ read S5 s = word_add sp (word 11296) /\ read S6 s = word_add sp (word 13344) /\
           (!r. r<4 ==> !i. i<1024 ==> read(memory :> bytes16(word_add sp (word(7200+2048*r+2*i)))) s =
                                      rv32_keypair_mword rho r i) /\
           (?es. read events s = APPEND es e /\ es = f sp rho pc /\ memaccess_inbounds es
            [word_sub sp (word 3328),3328;word_add sp (word 7200),8192;word_add sp (word 5152),226;
             word_add sp (word 15456),32;ea,el;word(pc+got_memset),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192]
            [word_sub sp (word 3328),3328;word_add sp (word 7200),8192;word_add sp (word 5152),226]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 3328),3328);memory :> bytes(word_add sp (word 7200),8192);
                  memory :> bytes(word_add sp (word 5152),226)])`;;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_INDCPA_MATRIX_K4_RULE ?(functional=false) ?(only_memset=false) rejection =
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem1024_indcpa_keypair_derand" in
  let norm = RV32_KEYPAIR_LOCAL_NORM in let ptr n = vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let split = MESON[] `(!j i. j<4 /\ i<256 ==> P j i) <=> (!j. j<4 ==> !i. i<256 ==> P j i)` in
  let call row j =
    let s = st j and r = mk_small_numeral row in
    let inp = vsubst[r,`r:num`] `\j. APPEND (rho:byte list) [word j;word r]`
    and out = vsubst[mk_small_numeral(7200+2048*row),`off:num`] `\j. word_add sp (word(off+512*j)):int32` in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    MAP_EVERY (fun i ->
      MP_TAC(CONV_RULE norm (SPECL[ptr(5152+64*i);`rho:byte list`;r;mk_small_numeral i;s] RV32_MATRIX_SEED_K4)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--3) THEN
    REMOVE_THEN "rej" (fun th -> MP_TAC(RV32_KEYPAIR_BLOCK_SPEC s [out;ptr 5152;inp;
                                      `pc:num`;`val(mc:int32)`;`mr:num`;`sp:int32`;mk_comb(`read RA`,s)] th) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;split;MAP;APPEND;RV32_FORALL_FOUR;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      CONV_TAC norm THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC norm THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
      ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
      RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+1)) THEN LABEL_TAC "rej" th) in
  let jump first site row =
    RV32_IMAGE_STEPS_TAC exec (first--(site-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_rej_uniform_x4):int32` site THEN call row site in
  let row_values r =
    let pred = vsubst[mk_small_numeral(7200+2048*r),`off:num`;mk_small_numeral r,`r:num`]
      `\n j i. read(memory :> bytes16(word_add sp (word(off+2*n)))) (s75:riscvstate) =
              iword(mlkem_sample_ntt(APPEND rho [word j;word r]) i)` in
    let ft = CONV_RULE norm (SPECL[`4`;pred] RV32_KEYPAIR_FLATTEN) in
    REWRITE_TAC[rv32_keypair_mword] THEN MATCH_MP_TAC ft THEN REWRITE_TAC[split;RV32_FORALL_FOUR] THEN CONV_TAC norm THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IWORD_IVAL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[LEFT_ADD_DISTRIB;GSYM ADD_ASSOC] THEN CONV_TAC norm THEN ASM_SIMP_TAC[] in
  let outer,body = strip_forall RV32_INDCPA_MATRIX_K4_FULL_STMT in
  let lib,rhs = dest_imp body in
  let stmt = list_mk_forall(outer,mk_imp((if only_memset then lhand lib else lib),rhs)) in
  prove(rv32_keypair_block_stmt functional stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
     bind "rej" (MATCH_MP(SPEC_ALL rejection) (if only_memset then lib else CONJUNCT1 lib))) THEN
    bind "stage" RV32_INDCPA_MATRIX_SEEDS_K4 THEN RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    ABBREV_TAC `rr = read(memory :> bytes256(word_add sp (word 15456))) s0` THEN
    SUBGOAL_THEN `val(rr:int256) = num_of_bytelist rho` ASSUME_TAC THENL
     [EXPAND_TAC "rr" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE];ALL_TAC] THEN
    RV32_RANDOM_CALL_TAC exec "stage" [`read events s`;`sp:int32`;`rr:int256`;`pc:num`] 1 THEN
    call 0 1 THEN jump 3 22 1 THEN jump 24 48 2 THEN jump 50 74 3 THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[RV32_FORALL_FOUR] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST (map row_values (0--3) @ [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]));;

let RV32_INDCPA_MATRIX_K4_FULL = assuming_proofs (fun () -> RV32_INDCPA_MATRIX_K4_RULE
  MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
