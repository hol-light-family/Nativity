(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;

let rv32_enc_matrix_value = new_definition
 `rv32_enc_matrix_value (rho:byte list) q i:int16 =
      iword(mlkem_sample_ntt(APPEND rho [word q;word(i DIV 256)]) (i MOD 256))`;;

let RV32_ENC_MATRIX_VALUE_STMT =
 `!k rho. (!j q. j<k /\ q<k ==> mlkem_samplentt_terminates(APPEND rho [word q;word j]))
    ==> (!q. q<k ==> !i. i<256*k ==> abs(ival(rv32_enc_matrix_value rho q i))<= &4096) /\
        (!q. q<k ==> !j. j<k ==> !i. i<256 ==>
             ival(rv32_enc_matrix_value rho q (256*j+i))=mlkem_sample_ntt(APPEND rho [word q;word j]) i)`;;

let RV32_ENC_MATRIX_VALUE = assume_spec RV32_ENC_MATRIX_VALUE_STMT;;

(* Present the four K2 polynomials with the same row index as K3 and K4. *)
let rv32_enc_matrix_k2_flat_rule full =
  let outer,b=strip_forall(concl full) in let imports,ex=dest_imp b in
  let traced=is_exists ex in let all=if traced then snd(dest_exists ex) else ex in
  let args,imp=strip_forall all in let dom,ens=dest_imp imp in
  let head,args'=strip_comb ens in
  let step,pre,post,frame=match args' with [a;b;c;d]->a,b,c,d | _->failwith "Expected an ensures statement" in
  let s,q=dest_abs post in
  let old=find is_forall(conjuncts q) in
  let flat=`!q. q<2 ==> !i. i<512 ==> read(memory :> bytes16(word_add sp (word(6176+1024*q+2*i)))) s=
                                   rv32_enc_matrix_value rho q i` in
  let all'=list_mk_forall(args,mk_imp(dom,list_mk_comb(head,[step;pre;mk_abs(s,subst[flat,old] q);frame]))) in
  let goal=list_mk_forall(outer,mk_imp(imports,(if traced then mk_exists(fst(dest_exists ex),all') else all'))) in
  prove(goal,MAP_EVERY X_GEN_TAC outer THEN DISCH_THEN(fun lib->let th=MP(SPECL outer full) lib in
      if traced then let f=fst(dest_exists ex) in X_CHOOSE_THEN f (LABEL_TAC "sample") th THEN EXISTS_TAC f
      else LABEL_TAC "sample" th) THEN
    MAP_EVERY X_GEN_TAC args THEN DISCH_TAC THEN REMOVE_THEN "sample" (MP_TAC o SPECL args) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN
      CONJ_TAC THENL [ALL_TAC;ACCEPT_TAC th]) THEN BETA_TAC THEN X_GEN_TAC `s:riscvstate` THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`2*q+i DIV 256`;`i MOD 256`] o check(fun th->is_forall(concl th) && free_in `mlkem_sample_ntt` (concl th))) THEN
    ASM_SIMP_TAC[ARITH_RULE `q<2 /\ i<512 ==> 2*q+i DIV 256<4`;ARITH_RULE `i<512 ==> i DIV 256<2`;DIV_MULT_ADD;MOD_MULT_ADD;DIV_LT;MOD_LT;ADD_CLAUSES;ARITH;
       ARITH_RULE `i MOD 256<256`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;rv32_enc_matrix_value;
       ARITH_RULE `(6176+512*(2*q+i DIV 256))+2*(i MOD 256)=6176+1024*q+2*i`] THEN MESON_TAC[IWORD_IVAL]);;

let RV32_ENC_MATRIX_K2_FLAT = assuming_proofs (fun () -> rv32_enc_matrix_k2_flat_rule RV32_ENC_MATRIX_K2_FULL);;
