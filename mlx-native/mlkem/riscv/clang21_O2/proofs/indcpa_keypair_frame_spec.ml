(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;

let RV32_NONZERO_BELOW_SP_STMT =
 `!sp:int32 depth k. 0 < k /\ k <= depth /\
     nonoverlapping (word 0,1) (word_sub sp (word depth),depth)
     ==> ~(word_sub sp (word k) = word 0)`;;

let RV32_NONZERO_BELOW_SP = assume_spec RV32_NONZERO_BELOW_SP_STMT;;

(* The fourth CBD output is optional. The K2 call at 0x8a14 and the K4
   calls at 0x343c and 0x3494 pass an address inside the aligned local
   frame. K3 explicitly requests three outputs and passes zero. *)
let RV32_KEYPAIR_NOISE_NONNULL_RULE frame offsets =
  let n = mk_small_numeral in
  let local = vsubst[n frame,`frame:num`]
    `word_and (word_sub sp (word frame)) (word 4294967264):int32` in
  let stmt = list_mk_forall([`sp:int32`;`depth:num`],mk_imp
    (vsubst[n(frame+16),`minimum:num`]
      `aligned 16 (sp:int32) /\ minimum <= depth /\
       nonoverlapping (word 0,1) (word_sub sp (word depth),depth)`,
     list_mk_conj(map (fun j -> vsubst[local,`buf:int32`;n j,`j:num`]
                              `~(word_add buf (word j) = word 0:int32)`) offsets))) in
  let before = vsubst[n(frame+32),`k:num`] `word_sub sp (word k):int32` in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC before CHECKPK2_BUFFER_ADDRESS) THEN
    ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[WORD_RULE(vsubst[n frame,`f:num`;n(frame+32),`g:num`]
                 `word_add (word_sub sp (word g)) (word 32):int32 = word_sub sp (word f)`)] THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THEN
    W(fun (_,w) -> let addr = lhand(dest_neg w) in
      let _,off = dest_comb addr in let j = dest_small_numeral(rand off) in
      let f = if rand(rator addr) = vsubst[n frame,`f:num`] `word_sub sp (word f):int32`
              then frame else frame+16 in
      let distance = n(f-j) in
      let below = vsubst[distance,`k:num`] `word_sub sp (word k):int32` in
      REWRITE_TAC[WORD_RULE(mk_eq(addr,below))] THEN
      MATCH_MP_TAC(SPECL[`sp:int32`;`depth:num`;distance] RV32_NONZERO_BELOW_SP) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC));;

let MLKEM512_INDCPA_KEYPAIR_NOISE_NONNULL = assuming_proofs (fun () ->
  RV32_KEYPAIR_NOISE_NONNULL_RULE 5856 [3104]);;
let MLKEM1024_INDCPA_KEYPAIR_NOISE_NONNULL = assuming_proofs (fun () ->
  RV32_KEYPAIR_NOISE_NONNULL_RULE 15584 [2592;6688]);;
