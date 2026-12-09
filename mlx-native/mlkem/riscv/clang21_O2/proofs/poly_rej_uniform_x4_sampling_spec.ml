(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_round_spec.ml";;

let RV32_REJ_MORE_IFF_STMT =
 `!inp n. (!j. j<4 ==> mlkem_samplentt_terminates((inp:num->byte list) j)) /\
    n<=rv32_rej_refills inp ==>
    ((LENGTH(rv32_rej_samples (inp 0) n)<256 \/ LENGTH(rv32_rej_samples (inp 1) n)<256 \/
      LENGTH(rv32_rej_samples (inp 2) n)<256 \/ LENGTH(rv32_rej_samples (inp 3) n)<256)
     <=> n<rv32_rej_refills inp)`;;

let RV32_REJ_MORE_IFF = assume_spec RV32_REJ_MORE_IFF_STMT;;

let RV32_REJ_X4_SAMPLING_PROOF () =
  let initial = RV32_REJ_X4_INITIAL_ROUND and refill = RV32_REJ_X4_REFILL_ROUND in
  let public = rv32_rej_four rv32_rej_out @ [`sp:int32`;`inp:num->byte list`;`pc:num`] in
  let imports = [`mc:num`;`mf:num`;`mr:num`] and i=`i:num` and count=`rv32_rej_refills inp` in
  let image=`ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr)` in
  let req = list_mk_conj(rv32_rej_round_req :: rv32_rej_four(fun j ->
     vsubst[rv32_rej_out j,`p:int32`;rv32_rej_seed j,`b:byte list`]
       `aligned 2 (p:int32) /\ LENGTH(b:byte list)=34 /\ mlkem_samplentt_terminates b`)) in
  let first = mk_var("first",type_of(fst(dest_exists(concl initial)))) and
      again = mk_var("again",type_of(fst(dest_exists(concl refill)))) in
  let trace n = vsubst[n,`n:num`;list_mk_comb(first,public),`first:(32 address_uarch_event)list`;
                    list_mk_comb(again,public),`again:num->(32 address_uarch_event)list`]
                    `APPEND (ENUMERATEL n (again:num->(32 address_uarch_event)list)) first` in
  let at = vsubst[rv32_rej_round_writes,`ws:(int32#num)list`] in
  let pred l=mk_abs(`s:riscvstate`,list_mk_conj l) in
  let event e = vsubst[e,`tr:(32 address_uarch_event)list`](at
    `read events s=APPEND tr e /\ memaccess_inbounds tr (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`) in
  let inv = mk_abs(i,pred([image;`read SP s=sp`;mk_imp(mk_binop `(<):num->num->bool` i count,
      list_mk_conj(rv32_rej_round_setup i));event(trace i)] @ rv32_rej_round_sponge `3+i` @ rv32_rej_round_data i)) in
  let pre = pred([image;rv32_rej_reg `PC` (rv32_rej_pc 0xaf04);`read SP s=sp`;`read events s=e`] @
           rv32_rej_round_sponge `0` @ rv32_rej_four(fun j->rv32_rej_reg (el j rv32_rej_output_regs) (rv32_rej_out j))) in
  let output j = vsubst[rv32_rej_out j,`r:int32`;rv32_rej_seed j,`b:byte list`]
    `!i. i<256 ==> ival(read(memory :> bytes16(word_add r (word(2*i)))) s)=mlkem_sample_ntt b i` in
  let f = mk_var("f",type_of first) in
  let post = pred([rv32_rej_reg `PC` (rv32_rej_pc 0xb3f0)] @ rv32_rej_four output @
      [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`] (at
       `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
          (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`)]) in
  let stmt = mk_exists(f,list_mk_forall(`e:(32 address_uarch_event)list`::public @ imports,
                   mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;rv32_rej_round_frame]))) in
  let terminal = rhs(concl(BETA_CONV(mk_comb(inv,count)))) in
  let next step =
    let n=if step then `i+1` else `0` and label=if step then "again" else "first" in
    MP_TAC(SPECL[`inp:num->byte list`;n] RV32_REJ_MORE_IFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RV32_FORALL_FOUR] THEN ASM_ARITH_TAC;DISCH_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if step then FIRST_ASSUM(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS(MP th (ASSUME `i<rv32_rej_refills inp`))))
     else ALL_TAC) THEN
    USE_THEN label (MP_TAC o SPECL([`read events s0`] @ public @ (if step then [i] else []) @ imports)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND;ALLPAIRS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC RV32_REJ_X4_EXEC "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    FIRST_ASSUM(fun th->if is_eq(concl th) && is_var(lhs(concl th)) && type_of(lhs(concl th))=`:(32 address_uarch_event)list`
      then SUBST_ALL_TAC th else failwith "round trace") THEN
    W(fun (asl,_) -> MAP_EVERY ASSUME_TAC (flat(map (CONJUNCTS o REWRITE_RULE[APPEND;MEMACCESS_INBOUNDS_APPEND])
      (filter(fun th -> fst(strip_comb(concl th))=`memaccess_inbounds:(32 address_uarch_event)list->(int32#num)list->(int32#num)list->bool`)
              (map snd asl))))) THEN
    (if step then ASM_CASES_TAC `i+1<rv32_rej_refills inp` else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ENUMERATEL_ADD1;ENUMERATEL;APPEND;ADD_CLAUSES;GSYM APPEND_ASSOC;
      COND_RAND;MEMACCESS_INBOUNDS_APPEND;LT_REFL;ARITH_RULE `0<r <=> ~(r=0)`] THEN
    TRY (REWRITE_TAC[memaccess_inbounds_def;ALL] THEN NO_TAC) in
  let finish =
    ENSURES_INIT_TAC "s0" THEN MP_TAC(SPEC `inp:num->byte list` RV32_REJ_REFILLS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RV32_FORALL_FOUR];ALL_TAC] THEN
    DISCH_THEN(fun th->let counts=CONJUNCTS(REWRITE_RULE[RV32_FORALL_FOUR] (CONJUNCT1 th)) in
       RULE_ASSUM_TAC(REWRITE_RULE counts) THEN MAP_EVERY ASSUME_TAC counts) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND;ARITH_RULE `2*256=512`]) THEN
    MAP_EVERY(fun j -> let th=SPECL[rv32_rej_out j;rv32_rej_seed j;count;`s0:riscvstate`] RV32_REJ_STREAM_OUTPUT in
      let l,r=dest_conj(fst(dest_imp(concl th))) in
      FIRST_ASSUM(fun a->if concl a=l then FIRST_ASSUM(fun b->if concl b=r then ASSUME_TAC(MP th (CONJ a b))
             else failwith "sample bytes") else failwith "sample length")) (0--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      TRY(FIRST_ASSUM(fun th -> if concl th=`rv32_rej_refills inp=0` then RULE_ASSUM_TAC(REWRITE_RULE[th])
                        else failwith "initial block")) THEN ASM_REWRITE_TAC[]] in
  prove(stmt,
    X_CHOOSE_THEN first (LABEL_TAC "first") initial THEN X_CHOOSE_THEN again (LABEL_TAC "again") refill THEN
    EXISTS_TAC(list_mk_abs(public,trace count)) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[APPEND;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ASM_CASES_TAC `rv32_rej_refills inp=0` THENL
     [ENSURES_SEQUENCE_TAC `pc+0xb3f0` terminal THEN CONJ_TAC THENL [next false;finish];
      ENSURES_WHILE_UP2_TAC count `pc+0xb178` `pc+0xb3f0` inv THEN REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;next false;X_GEN_TAC i THEN STRIP_TAC THEN next true;finish]]);;

let RV32_REJ_X4_SAMPLING = assuming_proofs RV32_REJ_X4_SAMPLING_PROOF;;
