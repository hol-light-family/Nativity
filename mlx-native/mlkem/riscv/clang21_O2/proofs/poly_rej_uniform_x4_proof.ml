(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_rule_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_correct_spec.ml";;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(let zero=RV32_REJ_X4_ABI_ALIGNED and extra=RV32_REJ_X4_ABI_REALIGNED in
  let head th = let _,p=strip_forall(concl th) in type_of(fst(dest_exists(snd(dest_imp p)))) in
  let f0=mk_var("f0",head zero) and f16=mk_var("f16",head extra) in
  let all=rv32_rej_four and b j=mk_var("b"^string_of_int j,`:byte list`) in
  let lookup xs=vsubst[mk_list(xs,`:byte list`),`bs:(byte list)list`] `\j. EL j (bs:(byte list)list)` in
  let low n=vsubst[mk_small_numeral n,`n:num`] `word_sub sp (word n):int32` in
  let context=[`pc:num`;`sp:int32`;`ra:int32`] in
  let public=all rv32_rej_out @ [`seed:int32`] @ all b @ context in
  let trace f d=list_mk_comb(f,all rv32_rej_out @ [`seed:int32`;lookup(all b);`pc:num`;low d;`ra:int32`]) in
  let witness=list_mk_abs(public,mk_cond(`aligned 32 (sp:int32)`,trace f0 3328,trace f16 3344)) in
  let apply delta =
    let n=3328+delta in
    let align=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,
       (if delta=0 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`)),
       mk_comb(`aligned 32:int32->bool`,low n)),
       REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    let out=all(fun j->rv32_rej_lane j `out:num->int32`) and inp=all rv32_rej_seed in
    let norm=REWRITE_CONV[RV32_REJ_FOUR_COEFFICIENTS;RV32_FORALL_FOUR;ALLPAIRS;PAIRWISE;ALL;
          APPEND;MAP;NONOVERLAPPING_CLAUSES;LET_DEF;LET_END_DEF;WORD_ADD_0] THENC
             DEPTH_CONV NUM_MULT_CONV THENC REWRITE_CONV[WORD_ADD_0] THENC ONCE_DEPTH_CONV EL_CONV in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC norm THEN STRIP_TAC THEN
    USE_THEN (if delta=0 then "aligned" else "realigned") (MP_TAC o CONV_RULE norm o BETA_RULE o SPECL
       ([`e:(32 address_uarch_event)list`] @ out @ [`seed:int32`;lookup inp;`pc:num`;low n;`ra:int32`;`mc:num`;`mr:num`])) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC align THEN ASM_REWRITE_TAC[];
      W(fun (_,w)->let a,b=dest_imp w in
        let rec same x y = if aconv x y then ALPHA x y else
          if is_abs x then let v,u=dest_abs x and v',u'=dest_abs y in
            let w=vsubst[v,v'] u' in
            let rec select hs t = if is_conj t then
                CONJ (select hs (lhand t)) (select hs (rand t))
              else let th=find(fun th->aconv(concl th)t) hs in EQ_MP(ALPHA(concl th)t) th in
            ABS v (DEDUCT_ANTISYM_RULE (select (CONJUNCTS(ASSUME w)) u) (select (CONJUNCTS(ASSUME u)) w))
          else MK_COMB(same (rator x) (rator y),same (rand x) (rand y)) in
        ACCEPT_TAC(fst(EQ_IMP_RULE(same a b))))] in
  prove(MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
    REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
      X_CHOOSE_THEN f0 (LABEL_TAC "aligned") (MATCH_MP(SPEC_ALL zero) ext) THEN
      X_CHOOSE_THEN f16 (LABEL_TAC "realigned") (MATCH_MP(SPEC_ALL extra) ext)) THEN
    EXISTS_TAC witness THEN REPEAT GEN_TAC THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [apply 0;apply 16])));;
