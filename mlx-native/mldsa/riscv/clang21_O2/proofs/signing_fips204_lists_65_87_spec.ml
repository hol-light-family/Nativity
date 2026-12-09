(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

let mldsa_sign_wide_fips_lists l k skbytes sigbytes fieldbits offset eta2 p ok sigfun loop declass_ok =
  let n=mk_small_numeral in
  let at=vsubst[n l,`l:num`;n(256*k),`kwords:num`;n skbytes,`skbytes:num`;n sigbytes,`sigbytes:num`;
    n fieldbits,`fieldbits:num`;n offset,`offset:num`;n 768,`packlen:num`;n eta2,`eta2:num`;p,`params:mldsa_params`;
    lhs(concl ok),`ok:(num->byte)->num->num->bool`;lhs(concl sigfun),`sigfun:(num->byte)->num->num->num->byte`] in
  prove (at `!ext skl ml prel rndl. LENGTH skl=skbytes /\ LENGTH rndl=32 /\
   (!i. i<kwords ==> mldsa_field fieldbits (mldsa_slice offset packlen skl) i <= &eta2) ==>
   let key=(\j. EL j skl) in let mu=rv32_mldsa_mu ext skl ml prel in let m=num_of_bytelist mu in let r=num_of_bytelist rndl in
   mld_sign_status(mldsa_sign_mu params (SOME(mld_max_signing_attempts l)) skl mu rndl) =
     if ok key m r then MLD_OK,num_of_bytelist(list_of_seq(sigfun key m r) sigbytes)
     else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `mu=rv32_mldsa_mu ext skl ml prel` THEN
  SUBGOAL_THEN `LENGTH(mu:byte list)=64` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[rv32_mldsa_mu] THEN COND_CASES_TAC THEN
    REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ;LENGTH_MLDSA_SLICE];ALL_TAC] THEN
  SUBGOAL_THEN (at `list_of_seq (\j. EL j (skl:byte list)) skbytes=skl`) ASSUME_TAC THENL
   [ASM_MESON_TAC[LIST_OF_SEQ_EQ_SELF];ALL_TAC] THEN
  SUBGOAL_THEN `bytelist_of_num 64 (num_of_bytelist mu)=mu /\ bytelist_of_num 32 (num_of_bytelist rndl)=rndl`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BYTELIST_OF_NUM_OF_BYTELIST];ALL_TAC] THEN
  MP_TAC(SPECL [`\j. EL j (skl:byte list)`;`num_of_bytelist(mu:byte list)`;`num_of_bytelist(rndl:byte list)`]
    loop) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;declass_ok] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `mu:byte list` NUM_OF_BYTELIST_BOUND) THEN MP_TAC(SPEC `rndl:byte list` NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[ARITH_RULE `256 EXP 32=2 EXP 256`;ARITH_RULE `256 EXP 64=2 EXP 512`] THEN MESON_TAC[]);;

let MLDSA_SIGN65_FIPS_LIST_RESULT  = assuming_proofs (fun () ->
  mldsa_sign_wide_fips_lists 5 6 4032 3309 4 768 8 `mldsa65` mld_sign_ok_65 mld_sign_sig_65
  MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_LOOP_FIPS204_RESULT MLDSA_SIGN65_DECLASS_OK);;

let MLDSA_SIGN87_FIPS_LIST_RESULT  = assuming_proofs (fun () ->
  mldsa_sign_wide_fips_lists 7 8 4896 4627 3 800 4 `mldsa87` mld_sign_ok_87 mld_sign_sig_87
  MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_LOOP_FIPS204_RESULT MLDSA_SIGN87_DECLASS_OK);;
