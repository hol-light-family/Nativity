(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_copies_spec.ml";;

let RV32_GEN_MATRIX_COPIES_K3_AT_PROOF () =
  let exec=MLKEM_RANDOM_WRAPPER_EXEC "mlkem768_gen_matrix" and sites=rv32_matrix_seed_copies in
  let outer,b=strip_forall(concl RV32_GEN_MATRIX_COPIES_K3_FULL) in
  let stmt=list_mk_forall(outer,mk_imp(sites,rand b)) in
  let pc=`pc:num` and guard=lhand(snd(dest_forall sites)) in
  let site n ret h =
    let args=[vsubst[mk_small_numeral ret,`r:num`] `word(pc+r):int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] in
    let lib=el n (CONJUNCTS(MP(SPEC pc h)(ASSUME guard))) in
    let th=GEN pc (DISCH guard (MP(SPECL args RV32_MEMCPY32_AT_PLT) lib)) in
    let th=REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM] th in
    let label="site"^string_of_int(1+6*n) in
    X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let invoke n =
    let state = mk_var("s"^string_of_int(n+4),`:riscvstate`) in
    RV32_IMAGE_STEPS_TAC exec (n--(n+3)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` (n+4) THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS state THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY o
                check(free_in state o concl)) THEN
    RV32_RANDOM_CALL_TAC exec ("site"^string_of_int n)
      ([`read events s`;`pc:num`;`read A0 s`;`seed:int32`;`word 32:int32`] @
       [`h:num`;`read RA s`]) (n+5) in
  prove(stmt,MAP_EVERY X_GEN_TAC outer THEN DISCH_THEN(fun h->MAP_EVERY(fun (j,r)->site j r h) [0,0xb9cc;1,0xb9e0;2,0xb9f4]) THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN MAP_EVERY(fun label->REMOVE_THEN label (fun th->LABEL_TAC label (MP (SPEC pc th) (CONJ (ASSUME `aligned 4096 (word pc:int32)`) (ASSUME `pc+libmlkem_size<=2 EXP 32`))))) ["site1";"site7";"site13"] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                   MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN MAP_EVERY invoke [1;7;13] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC
       (subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]; MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_COPIES_K3_AT = assuming_proofs RV32_GEN_MATRIX_COPIES_K3_AT_PROOF;;
