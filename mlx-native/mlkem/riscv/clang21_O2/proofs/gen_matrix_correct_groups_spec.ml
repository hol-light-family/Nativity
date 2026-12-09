(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_group_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_copies_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;

let rv32_gen_matrix_copies_correct_rule k full =
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_gen_matrix") in
  let invoke n =
    let state = mk_var("s"^string_of_int(n+4),`:riscvstate`) in
    RV32_IMAGE_STEPS_TAC exec (n--(n+3)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` (n+4) THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS state THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY o
                check(free_in state o concl)) THEN
    RV32_RANDOM_CALL_TAC exec "copy"
      [`pc:num`;`read A0 s`;`seed:int32`;`word 32:int32`;`h:num`;`read RA s`] (n+5) in
  prove(dec_correct_stmt(concl(BETA_RULE full)), REPEAT GEN_TAC THEN DISCH_THEN(fun lib->
    LABEL_TAC "copy" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT) lib)) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                   MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN MAP_EVERY invoke [1;7;13] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY MONOTONE_MAYCHANGE_TAC);;

let RV32_GEN_MATRIX_COPIES_K3_CORRECT = assuming_proofs (fun () -> rv32_gen_matrix_copies_correct_rule 3 RV32_GEN_MATRIX_COPIES_K3_FULL);;
let RV32_GEN_MATRIX_COPIES_K4_CORRECT = assuming_proofs (fun () -> rv32_gen_matrix_copies_correct_rule 4 RV32_GEN_MATRIX_COPIES_K4_FULL);;

let rv32_gen_matrix_group_correct_rule k g transposed =
  let tagth=el (if transposed then 1 else 0) (el g
     (if k=3 then RV32_GEN_MATRIX_TAGS_K3 else RV32_GEN_MATRIX_TAGS_K4)) in
  let first,next=el g (if k=3 then [0xb9f4,0xba4c;0xba4c,0xbab0] else
    [0x2d9c,0x2df4;0x2df4,0x2e58;0x2e58,0x2ed4;0x2ed4,0x2f50]) in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_gen_matrix") in
  let num=mk_small_numeral and sp=`sp:int32` and a=`a:int32`  in
  let addr p i=if i=0 then p else vsubst[p,`p:int32`;num i,`i:num`] `word_add p (word i):int32` in
  let dest j=addr a (512*(4*g+j)) and source j=addr sp (64*j) in
  let coords j=let x=4*g+j in if transposed then x/k,x mod k else x mod k,x/k in
  let seed j=let lo,hi=coords j in vsubst[num lo,`lo:num`;num hi,`hi:num`] `APPEND (rho:byte list) [word lo;word hi]` in
  let pcs i=vsubst[num i,`off:num`] `word(pc+off):int32` in
  let proof=el (if transposed then 1 else 0) (el g (if k=3 then RV32_GEN_MATRIX_GROUPS_K3 else RV32_GEN_MATRIX_GROUPS_K4)) in
  let norm=REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let lookup f=let xs=map f (0--3) in let ty=type_of(hd xs) in
    mk_abs(`j:num`,list_mk_icomb "EL" [`j:num`;mk_list(xs,ty)]) in
  let split=MESON[] `(!j i. j<4 /\ i<256 ==> P j i) <=> (!j. j<4 ==> !i. i<256 ==> P j i)` in
  prove(dec_correct_stmt(concl proof), REPEAT GEN_TAC THEN DISCH_THEN(fun ext -> LABEL_TAC "rej"
     (MATCH_MP(SPEC_ALL MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT) ext)) THEN
    bind "tags" tagth THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_RANDOM_CALL_TAC exec "tags" [`read events s`;sp;a;`v:int32`;`pc:num`] 1 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    MAP_EVERY(fun j->let lo,hi=coords j in
      MP_TAC(CONV_RULE norm (SPECL[source j;`rho:byte list`;num hi;num lo;`s1:riscvstate`] RV32_GEN_MATRIX_INPUT)) THEN
      ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE] THEN DISCH_TAC) (0--3) THEN
    USE_THEN "rej" (MP_TAC o SPECL[lookup dest;sp;lookup seed;`pc:num`;`mc:num`;`mr:num`;sp;pcs next]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;split;RV32_FORALL_FOUR;MAP;APPEND;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV THENC norm) THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC norm THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32=4294967296`)] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_GROUPS_K3_CORRECT = assuming_proofs (fun () -> map (fun g->map (rv32_gen_matrix_group_correct_rule 3 g) [false;true]) (0--1));;
let RV32_GEN_MATRIX_GROUPS_K4_CORRECT = assuming_proofs (fun () -> map (fun g->map (rv32_gen_matrix_group_correct_rule 4 g) [false;true]) (0--3));;
