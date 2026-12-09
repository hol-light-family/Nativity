(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reached_44_spec.ml";;

let MLDSA_SIGN44_COUNT_FROM_RELEASE = prove
 (MLDSA_SIGN44_COUNT_FROM_RELEASE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;rv32_mldsa44_last] THEN
  ABBREV_TAC `m=minimal i. i<16382 /\ (R:num->num) i=13` THEN
  ASM_CASES_TAC `?i. i<16382 /\ (R:num->num) i=13` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME `(minimal i. i<16382 /\ (R:num->num) i=13)=m`] o
      GEN_REWRITE_RULE I [MINIMAL] o check (is_exists o concl)) THEN
    SUBGOAL_THEN `!i. i<16382 /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))=13 <=> i=m`
      (fun h->REWRITE_TAC[h;EXISTS_REFL;prove(`!m. (minimal i. i=m)=m`,
         GEN_TAC THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN BETA_TAC THEN MESON_TAC[LT_REFL])]) THEN
    X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(i<m)` MP_TAC THENL [ASM_MESON_TAC[];ASM_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_SUC_LE;LE_REFL]];
    SUBGOAL_THEN `~(?i. i<16382 /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))=13)`
       (fun th->REWRITE_TAC[th;ARITH]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `~(0=13)`]]);;

let MLDSA_SIGN44_NATTEMPTS = prove
 (MLDSA_SIGN44_NATTEMPTS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_sign_nattempts;mld_sign_ok;GSYM ADD1;ARITH] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGN44_COUNT_FROM_RELEASE) THEN
  GEN_TAC THEN REWRITE_TAC[mld_sign_declass_44;mld_sign_declass;mld_sign_nattempts;mld_sign_ok;GSYM ADD1;ARITH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_attempt_declass;mld_sign_rejn;mld_sign_attempt_rej;LET_DEF;LET_END_DEF]);;

let MLDSA_SIGN44_REACHED_RELEASE,MLDSA_SIGN44_LAST_SIGNATURE  =
  let _,_,_,_,_,rel,sigbytes=mldsa_sign44_model `sk:num->byte` `mu:num` `rnd:num` `i:num` in
  let subst tm=list_mk_forall([`sk:num->byte`;`mu:num`;`rnd:num`;`i:num`],
    vsubst[rel,`rel:num#num#(num->int32)#(num->byte)`;sigbytes,`sigbytes:num->byte`] tm) in
  prove(subst `i<=rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd) ==>
       mld_sign_declass_44 sk mu rnd i=rel`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[mld_sign_declass_44] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [mld_sign_declass] THEN
    ASM_SIMP_TAC[GSYM MLDSA_SIGN44_NATTEMPTS;LT_SUC_LE]),
  prove(subst `i=rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd) /\ mld_sign_ok_44 sk mu rnd ==>
      mld_sign_sig_44 sk mu rnd=sigbytes`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sign_sig_44;mld_sign_sig;GSYM mld_sign_ok_44;GSYM MLDSA_SIGN44_NATTEMPTS;
                                       ARITH_RULE `SUC i-1=i`] THEN ASM_REWRITE_TAC[]);;
