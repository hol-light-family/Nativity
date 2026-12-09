(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;

let rv32_indcpa_enc_product_result_rule k bridge =
  let vs,b=strip_forall(concl bridge) in let h,result=dest_imp b in
  let hs=conjuncts h and x=`X:num->num->int16` in
  let at=vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(256*k),`n:num`;mk_small_numeral(384*k),`packed:num`] in
  let term=at `!j q. j<k /\ q<k ==> mlkem_samplentt_terminates(APPEND(mlkem_slice packed 32 ek) [word q;word j])`
  and input=at `!q. q<k ==> !j. j<k ==> !i. i<256 ==>
        ival((X:num->num->int16) q (256*j+i))=mlkem_sample_ntt(APPEND(mlkem_slice packed 32 ek) [word q;word j]) i`
  and bound=at `!q. q<k ==> !i. i<n ==> abs(ival((X:num->num->int16) q i))<= &4096`
  and rows=at `!q. q<k ==> !p. p<128 ==> rv32_basemul_ok k ((X:num->num->int16) q) YH MC p
                             (U0(256*q+2*p)) (U0(256*q+2*p+1))`
  and inner=at `!p. p<128 ==> rv32_basemul_ok k TT YH MC p (V0(2*p)) (V0(2*p+1))` in
  let claim=list_mk_forall(x::vs,mk_imp(list_mk_conj([term;input;bound;rows;inner] @
                map(fun i->el i hs)[1;2;3;4;5;6;9;10;11;12]),result)) in
  let canon=prove(`!x:num. abs(ival(word(x MOD 4096):int16)) <= &4096`,
     GEN_TAC THEN SUBGOAL_THEN `x MOD 4096<4096` ASSUME_TAC THENL
      [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
     ASM_SIMP_TAC[IVAL_WORD_SMALL;ARITH_RULE `a<4096 ==> a<32768`;INT_ABS_NUM;INT_OF_NUM_LE] THEN ASM_ARITH_TAC) in
  let normal=DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_DIV_CONV THENC
       DEPTH_CONV NUM_MOD_CONV THENC DEPTH_CONV NUM_MULT_CONV in
  let product isrow =
    (if isrow then X_GEN_TAC `q:num` THEN X_GEN_TAC `p:num` THEN STRIP_TAC else X_GEN_TAC `p:num` THEN DISCH_TAC) THEN
    SUBGOAL_THEN `2*p<256 /\ 2*p+1<256` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    (if isrow then MAP_EVERY(fun j ->
      let fact=MP (SPEC(mk_small_numeral j)(MP(SPEC `q:num` (ASSUME input))(ASSUME(at `q<k`))))
                      (EQT_ELIM(NUM_REDUCE_CONV(at(vsubst[mk_small_numeral j,`j:num`] `j<k`)))) in
      ASSUME_TAC(REWRITE_RULE[ADD_CLAUSES](CONV_RULE normal fact))) (0--(k-1)) else ALL_TAC) THEN
    MP_TAC(if isrow then MP(SPEC `p:num` (MP(SPEC `q:num` (ASSUME rows))(ASSUME(at `q<k`))))(ASSUME `p<128`)
          else MP(SPEC `p:num` (ASSUME inner))(ASSUME `p<128`)) THEN
    REWRITE_TAC[rv32_basemul_ok;ARITH_RULE(at `256*k=n`)] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[canon;NUM_REDUCE_CONV `2 EXP 12`];ALL_TAC] THEN
    REWRITE_TAC[rv32_basemul_sum;rv32_basemul_slice;el(k-2)[ISUM_LT_2;ISUM_LT_3;ISUM_LT_4]] THEN
    CONV_TAC normal THEN REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES;GSYM ADD_ASSOC] THEN ASM_SIMP_TAC[INT_ADD_AC] in
  if frees claim<>[] || type_vars_in_term claim<>[] then failwith "Open encryption result";
  prove(claim,MAP_EVERY X_GEN_TAC (x::vs) THEN STRIP_TAC THEN MATCH_MP_TAC(SPECL vs bridge) THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:num`;`j:num`;`n:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(MESON[RV32_KEYPAIR_MATRIX_BOUNDS] `!b i. mlkem_samplentt_terminates b /\ i<256 ==> mlkem_sample_ntt b i < &3329`) THEN
      ASM_SIMP_TAC[] THEN NO_TAC;product true THEN NO_TAC;product false THEN NO_TAC]);;

let RV32_INDCPA_ENC_RESULT = assuming_proofs (fun () -> map2 rv32_indcpa_enc_product_result_rule [2;3;4]
  [RV32_KPKE_ENCRYPT_K2_RESULT;RV32_KPKE_ENCRYPT_K3_RESULT;RV32_KPKE_ENCRYPT_K4_RESULT]);;
