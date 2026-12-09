(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_seed_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_copies_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_group_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_step_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;

let rv32_gen_matrix_abi_rule k extra transposed =
  let symbol="mlkem"^string_of_int(256*k)^"_gen_matrix" in
  let sim=MLKEM_RANDOM_WRAPPER_EXEC symbol and depth=3648+extra in
  let num=mk_small_numeral and pc=`pc:num` and a=`a:int32` and seed=`seed:int32` in
  let rho=`rho:byte list` and mr=`mr:num` and local=`word_add lo (word 3328):int32` in
  let choose k3 k4=if k=3 then k3 else k4 in
  let scalar=MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let at=vsubst[num k,`k:num`;num(512*k*k),`size:num`;num depth,`depth:num`;num(layout symbol),`entry:num`;
    (if transposed then `\v:int32. ~(v=word 0)` else `\v:int32. v=word 0`),`mode:int32->bool`;
    (if transposed then `\rho i j. APPEND (rho:byte list) [word i:byte;word j]`
                   else `\rho i j. APPEND (rho:byte list) [word j:byte;word i]`),`input:byte list->num->num->byte list`] in
  let stmt=at `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
    ?f. !e a seed rho (v:int32) pc mr lo ra.
       aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 lo /\ mode v /\
       aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 2 a /\ LENGTH rho=32 /\
       (!i j. i<k /\ j<k ==> mlkem_samplentt_terminates(input rho i j)) /\
       PAIRWISE nonoverlapping [a,size;lo,depth] /\ ALLPAIRS nonoverlapping [a,size;lo,depth] [seed,32;word pc,libmlkem_size;ea,el]
       ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
             read PC s=word(pc+entry) /\ read SP s=word_add lo (word depth) /\ read RA s=ra /\
             C_ARGUMENTS [a;seed;v] s /\ read(memory :> bytes(seed,32)) s=num_of_bytelist rho /\
             read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
        (\s. read PC s=ra /\ (!i j h. i<k /\ j<k /\ h<256 ==>
             ival(read(memory :> bytes16(word_add a (word(512*(k*i+j)+2*h)))) s)=mlkem_sample_ntt(input rho i j) h) /\
             (?es. read events s=APPEND es e /\ es=f a seed rho v pc lo ra /\ memaccess_inbounds es
                 [a,size;lo,depth;seed,32;ea,el;word(pc+got_memcpy),4;word(pc+got_memset),4;
                  word(pc+rodata_mlk_KeccakF_RoundConstants),192] [a,size;lo,depth]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(a,size);memory :> bytes(lo,depth)])` in
  if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "Open gen_matrix ABI statement";
  let stack i=rv32_rej_at `lo:int32` i and st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let norm=REWRITE_CONV[WORD_RULE `word_sub (word_add lo (word 3328)) (word 1120):int32=word_add lo (word 2208)`] THENC
    RV32_REJ_NORM_CONV THENC DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV in
  let regs=0--8 and groups=choose RV32_GEN_MATRIX_GROUPS_K3 RV32_GEN_MATRIX_GROUPS_K4 in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let ev i=mk_comb(`read events`,st i) in
  let image i=RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st i) in
  let cleantrace=REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check(fun th->let l,r=dest_eq(concl th) in
               is_var l && type_of l=`:(32 address_uarch_event)list` && not(is_var r)))) in
  let run args n th=
    MP_TAC(CONV_RULE norm (BETA_RULE(SPECL(ev(n-1)::args) th))) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32=4294967296`)] THEN TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC sim ("s"^string_of_int n) THEN TRY(ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) THEN cleantrace in
  let group g=let i=19+g in image(i-1) THEN USE_THEN ("group"^string_of_int g)
     (run [a;local;`v:int32`;rho;pc;`val(mc:int32)`;mr] i) in
  let scalar_call =
    RV32_IMAGE_STEPS_TAC sim (21--26) THEN RV32_JALR_STEP_TAC sim `word(pc+mlkem_poly_rej_uniform):int32` 27 THEN
    image 27 THEN MP_TAC(CONV_RULE norm (SPECL[local;rho;`2`;`2`;st 27] RV32_GEN_MATRIX_INPUT)) THEN
    ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE;ARITH] THEN DISCH_TAC THEN
    USE_THEN "scalar" (run [rv32_rej_at a 4096;local;`APPEND (rho:byte list) [word 2;word 2]`;pc;`val(mc:int32)`;mr;
                           local;rv32_rej_pc 0xbacc] 28) in
  let mask=vsubst[stack(3328+extra),`p:int32`;local,`q:int32`] `word_and p (word 4294967264):int32=q` in
  let last=choose 28 22 in
  let cases=prove(vsubst[num k,`k:num`] `forall P:num->num->num->bool.
        (!i j h. i<k /\ j<k /\ h<256 ==> P i j h) <=> (!i. i<k ==> !j. j<k ==> !h. h<256 ==> P i j h)`,MESON_TAC[]) in
  let expand=prove(vsubst[num k,`k:num`] `!P:num->bool. (!i. i<k ==> P i) <=> Q P`
      |> vsubst[mk_abs(`P:num->bool`,list_mk_conj(map(fun i->mk_comb(`P:num->bool`,num i)) (0--(k-1)))),`Q:(num->bool)->bool`],
     GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]) in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib->
    bind "copies" (MATCH_MP(SPEC_ALL(choose RV32_GEN_MATRIX_COPIES_K3_FULL RV32_GEN_MATRIX_COPIES_K4_FULL)) (CONJUNCT2 lib)) THEN
    bind "clear" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) (CONJUNCT1 lib)) THEN
    (if k=3 then bind "scalar" (MATCH_MP(SPEC_ALL scalar) (CONJUNCT1 lib)) else ALL_TAC) THEN
    MAP_EVERY(fun g->bind ("group"^string_of_int g) (MATCH_MP(SPEC_ALL(el (if transposed then 1 else 0) (el g groups))) (CONJUNCT1 lib)))
              (0--(length groups-1))) THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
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
    run [local;seed;`seedword:int256`;pc] 17 (choose RV32_GEN_MATRIX_SEED_K3 RV32_GEN_MATRIX_SEED_K4) THEN
    SUBGOAL_THEN (vsubst[local,`z:int32`] `read(memory :> bytes(z,32)) s17=num_of_bytelist rho`) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RV32_KEYPAIR_SEED_VALUE] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    image 17 THEN USE_THEN "copies" (run [local;seed;`num_of_bytelist rho`;pc;`val(mf:int32)`;mr] 18) THEN
    MAP_EVERY group (0--(length groups-1)) THEN (if k=3 then scalar_call else ALL_TAC) THEN
    RV32_IMAGE_STEPS_TAC sim ((last+1)--(last+4)) THEN RV32_JALR_STEP_TAC sim `word(pc+plt_memset):int32` (last+5) THEN
    image(last+5) THEN FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    USE_THEN "clear" (run [pc;local;`word 0:int32`;`word 256:int32`;mk_comb(`read RA`,st(last+5))] (last+6)) THEN
    RV32_IMAGE_STEPS_TAC sim ((last+7)--(last+19)) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[cases;expand] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
          (lhs(hd(conjuncts b))))) THEN REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
          [UNIFY_REFL_TAC;RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_ABI_K3 = assuming_proofs (fun () -> map(fun d->map(rv32_gen_matrix_abi_rule 3 d) [false;true]) [0;16]);;
let RV32_GEN_MATRIX_ABI_K4 = assuming_proofs (fun () -> map(fun d->map(rv32_gen_matrix_abi_rule 4 d) [false;true]) [0;16]);;
