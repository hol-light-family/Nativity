(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

let MLDSA_SIGN44_LAST = prove
 (MLDSA_SIGN44_LAST_STMT,
  GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_last;LET_DEF;LET_END_DEF;MLD_MAX_SIGNING_ATTEMPTS_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
    ABBREV_TAC `j = minimal i. i < 16382 /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i)) = 13` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_TRANS];
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_MESON_TAC[ARITH_RULE `i < 16381 ==> i < 16382`;ARITH_RULE `16381 < 16382`]]);;

let MLDSA_SIGN44_REACHED = prove
 (MLDSA_SIGN44_REACHED_STMT,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?i. i < N /\ (P:num->bool) i` THEN
  ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `minimal j. j < N /\ (P:num->bool) j` THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
    REWRITE_TAC[ARITH_RULE `i < i + 1`] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

let MLDSA_SIGN44_DECLASS_OK = prove
 (MLDSA_SIGN44_DECLASS_OK_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `mld_sign_declass_44 sk mu rnd` MLDSA_SIGN44_LAST) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
  REWRITE_TAC[mld_sign_declass_44;mld_sign_ok_44;mld_sign_declass;mld_sign_nattempts;mld_sign_ok] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[prove
   (`!c d (x:num->int32) (y:num->byte).
      FST(SND(if c then d else 0,0,x,y)) = if c then FST(SND d) else 0`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[FST;SND]);
    mld_sign_attempt_declass;mld_sign_rejn;mld_sign_attempt_rej] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST;SND] THEN
  REWRITE_TAC[MESON[ARITH_RULE `~(0=13)`]
   `(if i < (if b then j+1 else N) then r else 0) = 13 <=>
    (if b then i < j+1 else i < N) /\ r = 13`] THEN
  MATCH_ACCEPT_TAC (GSYM(SPEC_ALL MLDSA_SIGN44_REACHED)));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC (SPEC `mld_sign_declass_44 sk mu rnd` MLDSA_SIGN44_LAST) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`;`rv32_mldsa44_last(mld_sign_declass_44 sk mu rnd)`;
    `\i. ~(FST(SND(mld_sign_declass_44 sk mu rnd i)) = 13)`;
    `\i. delta i (mld_sign_declass_44 sk mu rnd i):(32 address_uarch_event)list`;
    `rv32_mldsa44_loop_history pc delta (mld_sign_declass_44 sk mu rnd) e:num->(32 address_uarch_event)list`;
    `J:num->riscvstate->bool`;`C:riscvstate->riscvstate->bool`]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[rv32_mldsa44_loop_history];
    REWRITE_TAC[CONJUNCT1 rv32_mldsa44_loop_history;MLDSA_SIGN44_DECLASS_OK]]);;
