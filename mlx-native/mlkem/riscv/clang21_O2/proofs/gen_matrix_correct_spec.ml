(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_correct_groups_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;

let rv32_gen_matrix_abi_correct_rule k extra transposed =
  let symbol="mlkem"^string_of_int(256*k)^"_gen_matrix" in
  let sim=MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let num=mk_small_numeral and pc=`pc:num` and a=`a:int32` and seed=`seed:int32` in
  let rho=`rho:byte list` and mr=`mr:num` and local=`word_add lo (word 3328):int32` in
  let choose k3 k4=if k=3 then k3 else k4 in
  let scalar=MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT in
  let variant=el (if transposed then 1 else 0) (el (if extra=0 then 0 else 1) (choose RV32_GEN_MATRIX_ABI_K3 RV32_GEN_MATRIX_ABI_K4)) in
  let stack i=rv32_rej_at `lo:int32` i and st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let norm=REWRITE_CONV[WORD_RULE `word_sub (word_add lo (word 3328)) (word 1120):int32=word_add lo (word 2208)`] THENC
    RV32_REJ_NORM_CONV THENC DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV in
  let regs=0--8 and groups=choose RV32_GEN_MATRIX_GROUPS_K3_CORRECT RV32_GEN_MATRIX_GROUPS_K4_CORRECT in
  let ev i=mk_comb(`read events`,st i) in
  let image i=RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st i) in
  let run traced args n th=
    MP_TAC(CONV_RULE norm (BETA_RULE(SPECL((if traced then [ev(n-1)] else []) @ args) th))) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32=4294967296`)] THEN TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC sim ("s"^string_of_int n) THEN TRY(ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) in
  let group g=let i=19+g in image(i-1) THEN USE_THEN ("group"^string_of_int g)
     (run false [a;local;`v:int32`;rho;pc;`val(mc:int32)`;mr] i) in
  let scalar_call =
    RV32_IMAGE_STEPS_TAC sim (21--26) THEN RV32_JALR_STEP_TAC sim `word(pc+mlkem_poly_rej_uniform):int32` 27 THEN
    image 27 THEN MP_TAC(CONV_RULE norm (SPECL[local;rho;`2`;`2`;st 27] RV32_GEN_MATRIX_INPUT)) THEN
    ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE;ARITH] THEN DISCH_TAC THEN
    USE_THEN "scalar" (run false [rv32_rej_at a 4096;local;`APPEND (rho:byte list) [word 2;word 2]`;pc;`val(mc:int32)`;mr;
                           local;rv32_rej_pc 0xbacc] 28) in
  let mask=vsubst[stack(3328+extra),`p:int32`;local,`q:int32`] `word_and p (word 4294967264):int32=q` in
  let last=choose 28 22 in
  let cases=prove(vsubst[num k,`k:num`] `forall P:num->num->num->bool.
        (!i j h. i<k /\ j<k /\ h<256 ==> P i j h) <=> (!i. i<k ==> !j. j<k ==> !h. h<256 ==> P i j h)`,MESON_TAC[]) in
  let expand=prove(vsubst[num k,`k:num`] `!P:num->bool. (!i. i<k ==> P i) <=> Q P`
      |> vsubst[mk_abs(`P:num->bool`,list_mk_conj(map(fun i->mk_comb(`P:num->bool`,num i)) (0--(k-1)))),`Q:(num->bool)->bool`],
     GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]) in
  prove(dec_correct_stmt(concl(BETA_RULE variant)),REPEAT GEN_TAC THEN DISCH_THEN(fun lib->
    LABEL_TAC "copies" (MATCH_MP(SPEC_ALL(choose RV32_GEN_MATRIX_COPIES_K3_CORRECT RV32_GEN_MATRIX_COPIES_K4_CORRECT)) (CONJUNCT2 lib)) THEN
    LABEL_TAC "clear" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT) (CONJUNCT1 lib)) THEN
    (if k=3 then LABEL_TAC "scalar" (MATCH_MP(SPEC_ALL scalar) (CONJUNCT1 lib)) else ALL_TAC) THEN
    MAP_EVERY(fun g->LABEL_TAC ("group"^string_of_int g) (MATCH_MP(SPEC_ALL(el (if transposed then 1 else 0) (el g groups))) (CONJUNCT1 lib)))
              (0--(length groups-1))) THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN mask ASSUME_TAC THENL [UNDISCH_TAC `aligned 32 (lo:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN
      W(fun (_,w)->ACCEPT_TAC(BITBLAST_RULE w));ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(`aligned 32:int32->bool`,local)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j)
        (parse_term("S"^string_of_int j))) regs THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC sim (1--16) THEN
    ABBREV_TAC `seedword=read(memory :> bytes256 seed) s16` THEN
    SUBGOAL_THEN `val(seedword:int256)=num_of_bytelist rho` ASSUME_TAC THENL
     [EXPAND_TAC "seedword" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE];ALL_TAC] THEN
    run true [local;seed;`seedword:int256`;pc] 17 (choose RV32_GEN_MATRIX_SEED_K3 RV32_GEN_MATRIX_SEED_K4) THEN
    SUBGOAL_THEN (vsubst[local,`z:int32`] `read(memory :> bytes(z,32)) s17=num_of_bytelist rho`) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RV32_KEYPAIR_SEED_VALUE] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    image 17 THEN USE_THEN "copies" (run false [local;seed;`num_of_bytelist rho`;pc;`val(mf:int32)`;mr] 18) THEN
    MAP_EVERY group (0--(length groups-1)) THEN (if k=3 then scalar_call else ALL_TAC) THEN
    RV32_IMAGE_STEPS_TAC sim ((last+1)--(last+4)) THEN RV32_JALR_STEP_TAC sim `word(pc+plt_memset):int32` (last+5) THEN
    image(last+5) THEN FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    USE_THEN "clear" (run false [pc;local;`word 0:int32`;`word 256:int32`;mk_comb(`read RA`,st(last+5))] (last+6)) THEN
    RV32_IMAGE_STEPS_TAC sim ((last+7)--(last+19)) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[cases;expand] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_ABI_K3_CORRECT = assuming_proofs (fun () -> map(fun d->map(rv32_gen_matrix_abi_correct_rule 3 d) [false;true]) [0;16]);;
let RV32_GEN_MATRIX_ABI_K4_CORRECT = assuming_proofs (fun () -> map(fun d->map(rv32_gen_matrix_abi_correct_rule 4 d) [false;true]) [0;16]);;

let rv32_gen_matrix_correct_rule stmt variants =
  let public=[`a:int32`;`seed:int32`;`rho:byte list`;`transposed:int32`;`pc:num`] in
  let low d=vsubst[mk_small_numeral d,`d:num`] `word_sub sp (word d):int32` in
  let name d mode=Printf.sprintf "f%d_%d" d mode in
  let th d mode=el mode (el (if d=3648 then 0 else 1) variants) in
  let body d mode=
    let alignment=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,(if d=3648 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`)),
                  mk_comb(`aligned 32:int32->bool`,low d)),REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN STRIP_TAC THEN
    USE_THEN (name d mode) (MP_TAC o SPECL(public @ [`mr:num`;low d;`ra:int32`])) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alignment THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th->ASM_REWRITE_TAC[] THEN
        (MATCH_ACCEPT_TAC(BETA_RULE th) ORELSE
         MATCH_ACCEPT_TAC(REWRITE_RULE[ASSUME `transposed=word 0:int32`] th)))] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib->MAP_EVERY(fun d->MAP_EVERY(fun mode->
      LABEL_TAC (name d mode) (MATCH_MP(SPEC_ALL(th d mode)) lib)) [0;1]) [3648;3664]) THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THEN ASM_CASES_TAC `transposed=word 0:int32` THENL
     [body 3648 0;body 3648 1;body 3664 0;body 3664 1]);;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
