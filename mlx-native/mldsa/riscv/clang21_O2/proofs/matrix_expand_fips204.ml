(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_layout_spec.ml";;

let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_sample.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

(* Specialize the matrix coefficients to FIPS 204 RejNTTPoly.
   Its extended SHAKE128 input is rho followed by column and row. *)
let mldsa_rv32_matrix_expand_fips204 k l machine =
  let num=mk_small_numeral in
  let at=vsubst[num k,`rows:num`;num l,`cols:num`;num(256*k*l),`count:num`] in
  let imports,body=strip_forall(concl machine) in let ext,inner=dest_imp body in
  let args,run=strip_forall inner in let layout,ex=dest_imp run in
  let delta,call=dest_exists ex in let rest,impl=strip_forall call in let ens,xs=strip_comb impl in
  let s,post=dest_abs(el 2 xs) in let clauses=conjuncts post in
  let coeff=at `!i j n. i<rows /\ j<cols /\ n<256 ==>
     ival(read(memory :> bytes32(word_add mat (word(4*(256*(cols*i+j)+n))))) (s:riscvstate))=
       mldsa_rej_ntt_poly (APPEND seed [word j;word i]) n` in
  let updated=mk_abs(s,list_mk_conj(hd clauses::coeff::tl(tl clauses))) in
  let rho=`num_of_bytelist seed` in let bind=vsubst[rho,`rho:num`] in
  let stmt=list_mk_forall(imports,mk_imp(ext,list_mk_forall(map(fun a->if a=`rho:num` then `seed:byte list` else a)args,
    mk_imp(mk_conj(`LENGTH(seed:byte list)=32`,bind layout),mk_exists(delta,list_mk_forall(rest,
      bind(list_mk_comb(ens,[hd xs;el 1 xs;updated;el 3 xs])))))))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open FIPS matrix statement" in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL(map bind args)(MATCH_MP(SPECL imports machine)(ASSUME ext))) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN delta (LABEL_TAC "matrix")) THEN EXISTS_TAC delta THEN REPEAT GEN_TAC THEN
    USE_THEN "matrix" (fun th->let th=SPECL rest th in MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC(el 2(snd(strip_comb(concl th)))) THEN CONJ_TAC THENL [ALL_TAC;ACCEPT_TAC th]) THEN
    BETA_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN(at `256*(cols*i+j)+n<count`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL[num k;num l;rho;`i:num`;`j:num`;`n:num`] MLD_FIPS204_MATRIX_EXPAND) THEN
    MP_TAC(ISPEC `seed:byte list` NUM_OF_BYTELIST_BOUND) THEN ASM_REWRITE_TAC[ARITH] THEN
    SUBGOAL_THEN `bytelist_of_num 32 (num_of_bytelist seed)=seed` (fun th->REWRITE_TAC[th]) THENL
      [ASM_MESON_TAC[BYTELIST_OF_NUM_OF_BYTELIST];CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN MESON_TAC[]]);;
