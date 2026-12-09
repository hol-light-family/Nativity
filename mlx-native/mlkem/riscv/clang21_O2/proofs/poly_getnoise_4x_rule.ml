(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_cases_spec.ml";;

let RV32_NOISE_PUBLIC_RULE ?(functional=false) ?(safe=false) symbol local mixed stmt seed body_full body_three =
  let flags = if mixed then [false] else [false;true] in
  let label pad skip = "trace"^string_of_int pad^(if skip then "_three" else "_four") in
  let cases = flat(map (fun pad -> map (fun skip ->
    pad,skip,RV32_NOISE_CASE_RULE ~functional ~safe symbol local pad mixed skip stmt seed
      (if skip then body_three else body_full)) flags) [0;16]) in
  let ft = type_of(fst(dest_exists(snd(dest_imp(snd(strip_forall stmt)))))) in
  let ptrs = map (fun i -> mk_var("r"^string_of_int i,`:int32`)) (0--3) in
  let base pad = vsubst[mk_small_numeral(1792+local+pad),`n:num`] `word_sub sp (word n):int32` in
  let trace pad skip = list_mk_comb(mk_var(label pad skip,ft),ptrs@[`seed:int32`;`pc:num`;base pad;`ra:int32`]) in
  let branch pad = if mixed then trace pad false else mk_cond(`r3 = word 0:int32`,trace pad true,trace pad false) in
  let witness = list_mk_abs(ptrs@[`seed:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    mk_cond(`aligned 32 (sp:int32)`,branch 0,branch 16)) in
  let args pad = [`e:(32 address_uarch_event)list`] @ map (mk_comb o (fun i -> `out:num->int32`,mk_small_numeral i)) (0--3)
    @ [`seed:int32`;`sd:byte list`;`nonce:num->int32`;`pc:num`;`mr:num`;base pad;`ra:int32`] in
  let rules = [LET_DEF;LET_END_DEF;RV32_NOISE_LANES;RV32_FORALL_FOUR;
               WORD_RULE `word_add (word_sub x y) y:int32 = x`] in
  let aligned pad = prove(vsubst[base pad,`base:int32`;
    (if pad=0 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`),`ok:bool`]
    `aligned 16 (sp:int32) /\ ok ==> aligned 32 (base:int32)`,
    REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
  let select pad skip =
    SUBGOAL_THEN (mk_comb(`aligned 32:int32->bool`,base pad)) ASSUME_TAC THENL
     [MATCH_MP_TAC (aligned pad) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASSUM_LIST(fun ths ->
      let flags = filter (fun th -> let c = concl th in
        let b = if is_neg c then dest_neg c else c in
        b = `aligned 32 (sp:int32)` || b = `out 3 = word 0:int32`) ths in
      RULE_ASSUM_TAC(fun th -> if mem th flags || is_forall(concl th) then th else
        CONV_RULE(REWRITE_CONV flags THENC DEPTH_CONV WORD_NUM_RED_CONV) th)) THEN
    REMOVE_THEN (label pad skip) (MP_TAC o SPECL(if functional then tl(args pad) else args pad)) THEN
    ASM_REWRITE_TAC (APPEND::rules) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] in
  let null pad = if mixed then select pad false else
    ASM_CASES_TAC `out 3 = word 0:int32` THENL [select pad true;select pad false] in
  prove((if functional then dec_correct_stmt stmt else if safe then dec_safe_stmt stmt [] (fun q -> [hd q;last q]) else stmt), REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    MAP_EVERY (fun (pad,skip,th) ->
      let label = label pad skip and th = MATCH_MP(SPEC_ALL th) lib in
      RV32_KEYPAIR_BIND_BLOCK label th) cases) THEN
    (if functional then ALL_TAC else EXISTS_TAC witness) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;RV32_NOISE_LANES;RV32_FORALL_FOUR] THEN STRIP_TAC THEN
    ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [null 0;null 16]);;
