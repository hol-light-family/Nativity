(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_44_spec.ml";;

let MLDSA_SIGN44_COMPOSE_STAGES = prove
 (MLDSA_SIGN44_COMPOSE_STAGES_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_sign_stages;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(LABEL_TAC "stages") THEN GEN_REWRITE_TAC I [ensures] THEN
  X_GEN_TAC `si:riscvstate` THEN DISCH_TAC THEN
  REMOVE_THEN "stages" (MP_TAC o SPEC `si:riscvstate`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun stages ->
    let stable,rest = CONJ_PAIR stages in
    let initial,rest = CONJ_PAIR rest in
    let attempts,finish = CONJ_PAIR rest in
    let all_states = `\(s:riscvstate) (t:riscvstate). T` in
    let idempotent = prove(vsubst[all_states,`C:riscvstate->riscvstate->bool`] `(C:riscvstate->riscvstate->bool) ,, C = C`,
      REWRITE_TAC[FUN_EQ_THM;seq]) in
    let widen = prove(vsubst[all_states,`C:riscvstate->riscvstate->bool`]
        `rv32_mldsa44_retry_frame subsumed C`,REWRITE_TAC[subsumed]) in
    let input n = find (fun v -> name_of v = n) (frees(concl stages)) in
    let loop = REWRITE_RULE[LET_DEF;LET_END_DEF]
      (SPECL (map input ["pc";"sk";"mu";"rnd";"delta";"e";"J"] @ [all_states])
             MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP) in
    let run = MP loop (CONJ idempotent (CONJ widen (CONJ stable attempts))) in
    let sequence x y = MATCH_MP ENSURES_TRANS_SIMPLE (CONJ idempotent (CONJ x y)) in
    MP_TAC(SPEC `si:riscvstate` (REWRITE_RULE[ensures] (sequence initial (sequence run finish)))))) THEN
  REWRITE_TAC[]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR  =
  let args,eq = strip_forall(concl rv32_mldsa44_core_full) in
  let premise = lhs(snd(strip_forall(concl rv32_mldsa44_core_stages))) in
  prove(list_mk_forall(args,mk_imp(premise,rhs eq)),
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_core_stages] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MLDSA_SIGN44_COMPOSE_STAGES THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`\j. EL j (skl:byte list)`;`num_of_bytelist(rv32_mldsa_mu ext skl ml prel)`;
                          `num_of_bytelist(rndl:byte list)`] THEN ASM_SIMP_TAC[]);;
