(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_44_spec.ml";;

let MLDSA_SIGN_HINT_ENCODING_44 = prove
 (MLDSA_SIGN_HINT_ENCODING_44_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_CASES_TAC `t<80` THEN
  ASM_SIMP_TAC[mld_pack_hints;ARITH] THEN
  SUBGOAL_THEN `t=80 \/ t=81 \/ t=82 \/ t=83` MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_PATHS  =
  map mldsa_sign44_pack_hint_path (0--4);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  let stmt=rhs(concl(REWRITE_CONV[] (vsubst[`\h:num->bool. T`,`reaches:(num->bool)->bool`] mldsa_sign44_pack_hint_stmt))) in
  let args=[`sig:int32`;`a:int32`;`b:int32`;`tmp:int32`;`x:num->int32`;`B:num->byte`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let finish i=USE_THEN "fill" (fun ext->
    MATCH_MP_TAC (SPECL args (MATCH_MP (SPEC_ALL(el i MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_PATHS)) ext)) THEN
    ASM_REWRITE_TAC[]) in
  let rec cases i=if i=4 then finish i else
    ASM_CASES_TAC(vsubst[mk_small_numeral(256*(i+1)),`n:num`] `mld_hint_count (mld_polyvec_make_hint_88 x B) n<=80`) THENL
      [cases(i+1);finish i] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fill") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN cases 0);;
