(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_round_spec.ml";;

let RV32_REJ_SCALAR_REFILLS_STMT =
 `!b. mlkem_samplentt_terminates b ==> let t=rv32_rej_refills (\j:num. b) in
       LENGTH(rv32_rej_samples b t)=256 /\ (!i. i<t ==> LENGTH(rv32_rej_samples b i)<256)`;;

let RV32_REJ_SCALAR_REFILLS = assume_spec RV32_REJ_SCALAR_REFILLS_STMT;;

let RV32_REJ_SCALAR_MORE_STMT =
 `!b i. mlkem_samplentt_terminates b /\ i<=rv32_rej_refills (\j:num. b) ==>
     (LENGTH(rv32_rej_samples b i)<256 <=> i<rv32_rej_refills (\j:num. b))`;;

let RV32_REJ_SCALAR_MORE = assume_spec RV32_REJ_SCALAR_MORE_STMT;;

let RV32_REJ_SCALAR_SAMPLING_PROOF () =
  let public=[`r:int32`;`sp:int32`;`b:byte list`;`pc:num`] and imports=[`mc:num`;`mf:num`;`mr:num`] in
  let i=`i:num` and count=`rv32_rej_refills (\j:num. b)` in
  let first=mk_var("first",type_of(fst(dest_exists(concl RV32_REJ_SCALAR_INITIAL_ROUND)))) and
      again=mk_var("again",type_of(fst(dest_exists(concl RV32_REJ_SCALAR_REFILL_ROUND)))) in
  let f=mk_var("f",type_of first) in
  let trace n=vsubst[n,`n:num`;list_mk_comb(first,public),`first:(32 address_uarch_event)list`;
                    list_mk_comb(again,public),`again:num->(32 address_uarch_event)list`]
                    `APPEND (ENUMERATEL n (again:num->(32 address_uarch_event)list)) first` in
  let event tr=vsubst[tr,`tr:(32 address_uarch_event)list`;rv32_rej_scalar_ws,`ws:(int32#num)list`]
    `read events s=APPEND tr e /\ memaccess_inbounds tr (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws` in
  let pred cs=mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let inv=mk_abs(i,pred([rv32_rej_scalar_image;`read SP s=sp`;mk_imp(mk_binop `(<):num->num->bool` i count,
       list_mk_conj rv32_rej_scalar_setup);event(trace i);rv32_rej_scalar_sponge `3+i`] @ rv32_rej_scalar_data i)) in
  let pre=pred[rv32_rej_scalar_image;rv32_rej_reg `PC` (rv32_rej_pc 0xb4b4);`read SP s=sp`;`read S1 s=r`;`read events s=e`;
               rv32_rej_scalar_sponge `0`] in
  let post=pred[rv32_rej_reg `PC` (rv32_rej_pc 0xb5f8);
     `!i. i<256 ==> ival(read(memory :> bytes16(word_add r (word(2*i)))) s)=mlkem_sample_ntt b i`;
     vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`;rv32_rej_scalar_ws,`ws:(int32#num)list`]
       `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
          (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`] in
  let stmt=mk_exists(f,list_mk_forall(`e:(32 address_uarch_event)list`::public@imports,
     mk_imp(mk_conj(rv32_rej_scalar_req,`mlkem_samplentt_terminates b`),list_mk_icomb "ensures" [`riscv`;pre;post;rv32_rej_scalar_frame]))) in
  let terminal=rhs(concl(BETA_CONV(mk_comb(inv,count)))) in
  let next step =
    let n=if step then `i+1` else `0` in
    MP_TAC(SPECL[`b:byte list`;n] RV32_REJ_SCALAR_MORE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if step then FIRST_ASSUM(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS(MP th (ASSUME(mk_binop `(<):num->num->bool` i count))))) else ALL_TAC) THEN
    USE_THEN (if step then "again" else "first") (MP_TAC o SPECL([`read events s0`] @ public @ (if step then [i] else []) @ imports)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN
      MATCH_MP_TAC(CONJUNCT2(UNDISCH(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC `b:byte list` RV32_REJ_SCALAR_REFILLS)))) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC RV32_REJ_SCALAR_EXEC "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    FIRST_ASSUM(SUBST_ALL_TAC o check(fun th->let l,_=dest_eq(concl th) in is_var l && type_of l=`:(32 address_uarch_event)list`)) THEN
    W(fun (asl,_)-> MAP_EVERY ASSUME_TAC(flat(map (CONJUNCTS o REWRITE_RULE[APPEND;MEMACCESS_INBOUNDS_APPEND])
        (filter(fun th->fst(strip_comb(concl th))=`memaccess_inbounds:(32 address_uarch_event)list->(int32#num)list->(int32#num)list->bool`)
          (map snd asl))))) THEN
    (if step then ASM_CASES_TAC(mk_binop `(<):num->num->bool` n count) else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ENUMERATEL_ADD1;ENUMERATEL;APPEND;ADD_CLAUSES;GSYM APPEND_ASSOC;
        COND_RAND;MEMACCESS_INBOUNDS_APPEND;LT_REFL;ARITH_RULE `0<r <=> ~(r=0)`] THEN
    TRY(REWRITE_TAC[memaccess_inbounds_def;ALL] THEN NO_TAC) in
  let finish=
    ENSURES_INIT_TAC "s0" THEN
    (let eq=CONJUNCT1(MP (REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC `b:byte list` RV32_REJ_SCALAR_REFILLS))
                        (ASSUME `mlkem_samplentt_terminates b`)) in
     RULE_ASSUM_TAC(REWRITE_RULE[eq;ARITH_RULE `2*256=512`;APPEND]) THEN ASSUME_TAC eq) THEN
    (let th=SPECL[`r:int32`;`b:byte list`;count;`s0:riscvstate`] RV32_REJ_STREAM_OUTPUT in
     let l,r=dest_conj(fst(dest_imp(concl th))) in
     FIRST_ASSUM(fun x->if concl x=l then FIRST_ASSUM(fun y->if concl y=r then ASSUME_TAC(MP th (CONJ x y))
          else failwith "sample bytes") else failwith "sample length")) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      TRY(FIRST_ASSUM(fun th->if concl th=mk_eq(count,`0`) then RULE_ASSUM_TAC(REWRITE_RULE[th]) else fail())) THEN ASM_REWRITE_TAC[]] in
  prove(stmt,X_CHOOSE_THEN first (LABEL_TAC "first") RV32_REJ_SCALAR_INITIAL_ROUND THEN
    X_CHOOSE_THEN again (LABEL_TAC "again") RV32_REJ_SCALAR_REFILL_ROUND THEN
    EXISTS_TAC(list_mk_abs(public,trace count)) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[APPEND;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ASM_CASES_TAC(mk_eq(count,`0`)) THENL
     [ENSURES_SEQUENCE_TAC `pc+0xb5f8` terminal THEN CONJ_TAC THENL [next false;finish];
      ENSURES_WHILE_UP2_TAC count `pc+0xb574` `pc+0xb5f8` inv THEN REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC; next false;X_GEN_TAC i THEN STRIP_TAC THEN next true;finish]]);;

let RV32_REJ_SCALAR_SAMPLING = assuming_proofs RV32_REJ_SCALAR_SAMPLING_PROOF;;
