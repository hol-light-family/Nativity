(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_cases.ml";;

let RV32_NOISE_ETA2_RULE ?(mode=Dec_joint) symbol stmt seed =
  let cases = map(fun pad -> RV32_NOISE_ETA2_CASE_RULE ~mode symbol pad stmt seed) [0;16] in
  let ft = type_of(fst(dest_exists(snd(dest_imp(snd(strip_forall stmt)))))) in
  let base pad = vsubst[mk_small_numeral(848+pad),`n:num`] `word_sub sp (word n):int32` in
  let tr name pad = list_mk_comb(mk_var(name,ft),[`r:int32`;`seed:int32`;`pc:num`;base pad;`ra:int32`]) in
  let witness = list_mk_abs([`r:int32`;`seed:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    mk_cond(`aligned 32 (sp:int32)`,tr "aligned_trace" 0,tr "padded_trace" 16)) in
  let align pad = prove(vsubst[base pad,`base:int32`;
    (if pad=0 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`),`ok:bool`]
    `aligned 16 (sp:int32) /\ ok ==> aligned 32 (word_add base (word 592):int32)`,
    REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
  let select pad label =
    SUBGOAL_THEN (vsubst[base pad,`base:int32`] `aligned 32 (word_add base (word 592):int32)`) ASSUME_TAC THENL
     [MATCH_MP_TAC(align pad) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASSUM_LIST(fun ths -> let flag = find(fun th -> let c = concl th in c = `aligned 32 (sp:int32)` || c = `~aligned 32 (sp:int32)`) ths in
      RULE_ASSUM_TAC(fun th -> if is_forall(concl th) || th=flag then th else
        CONV_RULE(REWRITE_CONV[flag] THENC DEPTH_CONV WORD_NUM_RED_CONV) th)) THEN
    REMOVE_THEN label (MP_TAC o SPECL((if mode=Dec_functional then [] else [`e:(32 address_uarch_event)list`]) @ [`r:int32`;`seed:int32`] @
                                      (if mode=Dec_safety then [] else [`sd:byte list`]) @ [`nonce:int32`;
                                      `pc:num`;`mc:num`;`mr:num`;base pad;`ra:int32`])) THEN
    ASM_REWRITE_TAC[WORD_RULE `word_add (word_sub x y) y:int32=x`] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] in
  prove(rv32_noise_eta2_observe mode stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    MAP_EVERY(fun (name,th) -> RV32_KEYPAIR_BIND_BLOCK name (MATCH_MP(SPEC_ALL th) h))
      (zip ["aligned_trace";"padded_trace"] cases)) THEN
    (if mode=Dec_functional then ALL_TAC else EXISTS_TAC witness) THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
    ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [select 0 "aligned_trace";select 16 "padded_trace"]);;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE "mlkem512_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM512_NOISE_ETA2_SEED));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE "mlkem1024_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM1024_NOISE_ETA2_SEED));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE ~mode:Dec_functional "mlkem512_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM512_NOISE_ETA2_SEED));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE ~mode:Dec_safety "mlkem512_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM512_NOISE_ETA2_SEED));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE ~mode:Dec_functional "mlkem1024_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM1024_NOISE_ETA2_SEED));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  prove(MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
   MATCH_ACCEPT_TAC(RV32_NOISE_ETA2_RULE ~mode:Dec_safety "mlkem1024_poly_getnoise_eta2"
    MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT MLKEM1024_NOISE_ETA2_SEED));;
