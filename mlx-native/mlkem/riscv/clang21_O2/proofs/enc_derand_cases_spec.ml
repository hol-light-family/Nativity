(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_reject_spec.ml";;

(* Split Mendel's caller interface on the single public datum that chooses
   between the two paths. Both cases retain the original machine contract.
   Assemble the two public witnesses by selecting them on the same test. *)

let enc_derand_case_stmt valid stmt =
  let imports,body = strip_forall stmt in
  let premise,predicate = dest_imp body in
  let params = hd(snd(strip_comb predicate)) in
  let trace,call = dest_exists(rhs(concl(REWR_CONV rv32_enc_derand_full_contract predicate))) in
  let args,impl = strip_forall call in
  let side,ens = dest_imp impl in
  let ok = vsubst [params,`params:num#num#num#num#num`] `mlkem_ek_check params ek` in
  let side' = mk_conj((if valid then ok else mk_neg ok),side) in
  list_mk_forall(imports,mk_imp(premise,mk_exists(trace,list_mk_forall(args,mk_imp(side',ens)))));;

let ENC_DERAND_CASES_RULE stmt =
  let good = enc_derand_case_stmt true stmt and bad = enc_derand_case_stmt false stmt in
  let imports,body = strip_forall stmt in
  let params = hd(snd(strip_comb(rand body))) in
  let ok = vsubst [params,`params:num#num#num#num#num`] `mlkem_ek_check params ek` in
  let args = fst(strip_forall(snd(dest_exists(rhs(concl(REWR_CONV rv32_enc_derand_full_contract (rand body))))))) in
  let choice = vsubst [params,`params:num#num#num#num#num`]
    `\(ct:int32) (ss:int32) (pk:int32) (coins:int32) (ek:byte list) (pc:num) (sp:int32) (ra:int32).
       if mlkem_ek_check params ek then success ct ss pk coins ek pc sp ra
       else reject ct ss pk coins ek pc sp ra:(32 address_uarch_event)list` in
  let branch name =
    USE_THEN name (MP_TAC o SPECL args) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; POP_ASSUM(fun g -> REWRITE_TAC[g])] in
  prove(mk_imp(mk_conj(good,bad),stmt),
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yes") (LABEL_TAC "no")) THEN
    MAP_EVERY X_GEN_TAC imports THEN DISCH_TAC THEN
    MAP_EVERY (fun (label,name) -> USE_THEN label (fun th -> FIRST_ASSUM
      (ENC_GATE_CHOOSE name o MATCH_MP (SPECL imports th)))) ["yes","success";"no","reject"] THEN
    REWRITE_TAC[rv32_enc_derand_full_contract] THEN EXISTS_TAC choice THEN MAP_EVERY X_GEN_TAC args THEN
    DISCH_TAC THEN ASM_CASES_TAC ok THENL [branch "success"; branch "reject"]);;

let ENC_DERAND_K2_CASES = assuming_proofs (fun () -> ENC_DERAND_CASES_RULE MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;
let ENC_DERAND_K3_CASES = assuming_proofs (fun () -> ENC_DERAND_CASES_RULE MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;
let ENC_DERAND_K4_CASES = assuming_proofs (fun () -> ENC_DERAND_CASES_RULE MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;

let enc_derand_observation kind sites stmt =
  let stmt=match kind with Dec_joint->stmt | Dec_functional->dec_correct_stmt stmt
    | Dec_safety->dec_safe_stmt stmt [] (fun q->[hd q;el 1 q;last q]) in
  match sites with None->stmt | Some t->let vs,b=strip_forall stmt in
    list_mk_forall(vs,mk_imp(mk_conj(lhand b,t),rand b));;

let ENC_DERAND_REJECT_FIPS_RULE ?(kind=Dec_joint) ?sites params k stmt reject =
  let packed = 384*k and pklen = 384*k+32 and depth = 896*k+128 in
  let num = mk_small_numeral in
  let at = vsubst [num packed,`packed:num`; num pklen,`pklen:num`; num depth,`depth:num`] in
  let imports,body = strip_forall stmt in
  let big = el 5 (snd(strip_comb(rand body))) in
  let gap = num(dest_small_numeral big - depth) in
  let base = vsubst [big,`big:num`] `word_sub sp (word big):int32` in
  let shift = WORD_RULE (vsubst [big,`big:num`;gap,`gap:num`;num depth,`depth:num`]
     `word_sub sp (word depth):int32 = word_add (word_sub sp (word big)) (word gap)`) in
  let normalize = REWRITE_TAC[shift] THEN RULE_ASSUM_TAC(REWRITE_RULE[shift]) THEN
    ABBREV_TAC (mk_eq(`base:int32`,base)) in
  let prefix = at `num_of_bytelist ek MOD 2 EXP (8 * packed)` in
  let ok = CONV_RULE (DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE[GSYM params] (SPECL (striplist dest_pair (rhs(concl params)) @ [`ek:byte list`])
      ENC_DERAND_EK_CHECK_PREFIX)) in
  prove(enc_derand_observation kind sites (enc_derand_case_stmt false stmt),
    MAP_EVERY X_GEN_TAC imports THEN STRIP_TAC THEN
    FIRST_ASSUM (fun th -> ENC_GATE_BIND "reject" (MATCH_MP
      (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] reject)
      (if kind=Dec_functional then th else CONJUNCT2(MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] MEMSET_FULL_CONTRACT) th)))) THEN
    (if kind=Dec_functional then ALL_TAC else EXISTS_TAC(at `\(ct:int32) (ss:int32) (pk:int32) (coins:int32) (ek:byte list) (pc:num) (sp:int32) (ra:int32).
                      reject pk pc (word_sub sp (word depth)) ra:(32 address_uarch_event)list`)) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    USE_THEN "reject" (MP_TAC o SPECL ((if kind=Dec_functional then [] else [`e:(32 address_uarch_event)list`]) @ [`pk:int32`;prefix;
      `pc:num`;`val(mc:int32)`;`val(mr:int32)`;`sp:int32`;`ra:int32`])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN ((NONOVERLAPPING_TAC THEN NO_TAC) ORELSE (MP_TAC ok THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[] THEN NO_TAC));
      ALL_TAC] THEN
    DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[C_ARGUMENTS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if rand(concl th) = `num_of_bytelist ek` then
        MP_TAC(AP_THM(AP_TERM `(MOD):num->num->num` (REWRITE_RULE[READ_COMPONENT_COMPOSE] th))
             (at `2 EXP (8*packed)`)) else NO_TAC) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD; ARITH_RULE(at `MIN pklen packed = packed`)];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `e2:(32 address_uarch_event)list`)) THEN
      W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
      ASM_REWRITE_TAC[] THEN normalize THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      REWRITE_TAC[GSYM subsumed; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN normalize THEN REWRITE_TAC[ETA_AX] THEN SUBSUMED_MAYCHANGE_TAC]);;
let ENC_DERAND_K2_REJECT_FIPS = assuming_proofs (fun () -> ENC_DERAND_REJECT_FIPS_RULE mlkem512 2
  MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT ENC_DERAND_K2_REJECT);;
let ENC_DERAND_K3_REJECT_FIPS = assuming_proofs (fun () -> ENC_DERAND_REJECT_FIPS_RULE mlkem768 3
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT ENC_DERAND_K3_REJECT);;
let ENC_DERAND_K4_REJECT_FIPS = assuming_proofs (fun () -> ENC_DERAND_REJECT_FIPS_RULE mlkem1024 4
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT ENC_DERAND_K4_REJECT);;
