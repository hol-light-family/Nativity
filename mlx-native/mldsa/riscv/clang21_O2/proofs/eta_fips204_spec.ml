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

(* Interpret a 1024-byte polynomial buffer as a FIPS ring element.
   Each machine word also gives the signed, bounded representative. *)
let MLDSA_ETA_BUFFER_FIPS204_STMT =
 `!eta raw (nonce:byte) p s:riscvstate.
     LENGTH(raw:byte list)=64 /\
     mld_rej_eta_terminates eta (mld_shake256_stream 66 (num_of_bytelist raw+2 EXP 512*val nonce)) /\
     read(memory :> bytes(p,1024)) s=num_of_wordlist(list_of_seq(mld_poly_uniform_eta eta (num_of_bytelist raw) nonce) 256) ==>
     mldsa_poly (\i. ival(read(memory :> bytes32(word_add p (word(4*i)))) s))=
       mldsa_rej_bounded_poly eta (APPEND raw (bytelist_of_num 2 (val nonce))) /\
     (!i. i<256 ==> abs(ival(read(memory :> bytes32(word_add p (word(4*i)))) s))<= &(if eta=2 then 2 else 4))`;;

let MLDSA_ETA_BUFFER_FIPS204 = assume_spec MLDSA_ETA_BUFFER_FIPS204_STMT;;

let mldsa_rv32_poly_uniform_eta_fips eta full =
  let machine=CONV_RULE(TOP_DEPTH_CONV let_CONV)full in
  let imports,imp=strip_forall(concl machine) in let ext,inner=dest_imp imp in
  let outer,body=strip_forall inner in let layout,ex=dest_imp body in
  let trace,traced=dest_exists ex in let args,guarded=strip_forall traced in let valid,run=dest_imp guarded in
  let ens,xs=strip_comb run in let s,post=dest_abs(el 2 xs) in let clauses=conjuncts post in
  let coeff=vsubst[mk_small_numeral eta,`eta:num`]
   `!j. j<4 ==>
      mldsa_poly (\i. ival(read(memory :> bytes32(word_add (d j) (word(4*i)))) (s:riscvstate)))=
        mldsa_rej_bounded_poly eta (APPEND raw (bytelist_of_num 2 (val((nonce:num->byte) j)))) /\
      (!i. i<256 ==> abs(ival(read(memory :> bytes32(word_add (d j) (word(4*i)))) s))<= &(if eta=2 then 2 else 4))` in
  let update=mk_abs(s,list_mk_conj(hd clauses::coeff::tl(tl clauses))) in
  let bind=vsubst[`num_of_bytelist raw`,`seed:num`] in
  let stmt=list_mk_forall(imports,mk_imp(ext,list_mk_forall(outer,mk_imp(layout,mk_exists(trace,
    list_mk_forall(map(fun v->if v=`seed:num` then `raw:byte list` else v)args,mk_imp(mk_conj(`LENGTH(raw:byte list)=64`,bind valid),
      bind(list_mk_comb(ens,[hd xs;el 1 xs;update;el 3 xs]))))))))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open FIPS eta sampler" in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP(SPECL outer(MATCH_MP(SPECL imports machine)(ASSUME ext)))(ASSUME layout)) THEN
    DISCH_THEN(X_CHOOSE_THEN trace (LABEL_TAC "sample")) THEN EXISTS_TAC trace THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "valid")) THEN
    USE_THEN "valid" (fun h->USE_THEN "sample" (fun t->let th=MATCH_MP(SPECL(map bind args)t)h in
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2(snd(strip_comb(concl th)))) THEN
      CONJ_TAC THENL [ALL_TAC;ACCEPT_TAC th])) THEN BETA_TAC THEN X_GEN_TAC s THEN STRIP_TAC THEN
    SUBGOAL_THEN coeff ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL[mk_small_numeral eta;`raw:byte list`;`(nonce:num->byte) j`;
        `(d:num->int32) j`;s] MLDSA_ETA_BUFFER_FIPS204) THEN
      USE_THEN "valid" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]]);;
