(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_65_87_spec.ml";;

let MLDSA_SIGN_LAST = prove
 (MLDSA_SIGN_LAST_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rv32_mldsa_sign_last;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
    ABBREV_TAC `j = minimal i. i < bound /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i)) = tag` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_TRANS];
    ASM_SIMP_TAC[ARITH_RULE `0 < n ==> n - 1 < n /\ SUC(n-1) = n`] THEN
    ASM_MESON_TAC[ARITH_RULE `0 < n ==> n-1 < n`;LT_TRANS]]);;

let MLDSA_SIGN65_DECLASS_OK  =
  mldsa_sign_declass_ok 13106 18 mld_sign_declass_65 mld_sign_ok_65;;

let MLDSA_SIGN87_DECLASS_OK  =
  mldsa_sign_declass_ok 9361 24 mld_sign_declass_87 mld_sign_ok_87;;
