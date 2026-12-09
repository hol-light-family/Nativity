(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;

let RV32_KEYPAIR_PRODUCT_RULE k even odd =
  let at = vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(256*k),`n:num`] in
  let th = at `!rho sh r x y c p z w. p < 128 /\
     (!i. i < n ==> abs(ival(x i:int16)) <= &4096) /\
     (!j i. j < k /\ i < 256 ==> ival(x(256*j+i)) = mlkem_sample_ntt(APPEND rho [word j;word r]) i /\
                                 (ival(y(256*j+i):int16) == sh j i) (mod &3329)) /\
     (!j. j < k ==> (ival(c(128*j+p):int16) == ival(y(256*j+2*p+1)) * &17 pow (2*bitreverse7 p+1)) (mod &3329)) /\
     rv32_basemul_ok k x y c p z w
     ==> (ival z == &169 * rv32_keypair_product k rho sh r (2*p)) (mod &3329) /\
         (ival w == &169 * rv32_keypair_product k rho sh r (2*p+1)) (mod &3329)` in
  let a = `\j. mlkem_sample_ntt(APPEND (rho:byte list) [word j;word r])`
  and x = `\j i. ival((x:num->int16)(256*j+i))` and y = `\j i. ival((y:num->int16)(256*j+i))` in
  let row args lemma =
    MP_TAC(BETA_RULE(SPECL args lemma)) THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_CONG_REFL;GSYM ADD_ASSOC]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check(free_in `rv32_basemul_ok` o concl)) THEN
    ASM_REWRITE_TAC[rv32_basemul_ok;ARITH_RULE(at `256*k = n`);rv32_basemul_sum;rv32_basemul_slice;
                    el(k-2)[ISUM_LT_2;ISUM_LT_3;ISUM_LT_4]] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_DIV_CONV THENC
             DEPTH_CONV NUM_MOD_CONV THENC DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES;GSYM ADD_ASSOC] THEN
    SIMP_TAC[INT_ADD_AC] in
  prove(th,REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rv32_keypair_product] THEN
    SUBGOAL_THEN `2*p < 256 /\ 2*p+1 < 256` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [row [a;x;y;`\j. ival((c:num->int16)(128*j+p))`;`sh:num->num->int`;`ival(z:int16)`;`p:num`] even;
      row [a;x;y;`sh:num->num->int`;`ival(w:int16)`;`p:num`] odd]);;

let RV32_KEYPAIR_PRODUCT_K2 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_RULE 2 BASEMUL2_ROW_EVEN BASEMUL2_ROW_ODD);;
let RV32_KEYPAIR_PRODUCT_K3 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_RULE 3 BASEMUL3_ROW_EVEN BASEMUL3_ROW_ODD);;
let RV32_KEYPAIR_PRODUCT_K4 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_RULE 4 BASEMUL4_ROW_EVEN BASEMUL4_ROW_ODD);;
