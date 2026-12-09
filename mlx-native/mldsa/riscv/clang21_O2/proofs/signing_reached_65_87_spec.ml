(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_65_87_spec.ml";;

let mldsa_sign_wide_count bound tag =
  let at=vsubst[mk_small_numeral bound,`bound:num`;mk_small_numeral tag,`tag:num`] in
  prove ((at `!R D. let hit = \i. i<bound /\ R i=tag in
    let count=if ?i. hit i then SUC(minimal i. hit i) else bound in
    (!i. FST(SND(D i))=if i<count then R i else 0) ==> SUC(rv32_mldsa_sign_last bound tag D)=count`),
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;rv32_mldsa_sign_last] THEN
  ABBREV_TAC (at `m=minimal i. i<bound /\ (R:num->num) i=tag`) THEN
  ASM_CASES_TAC (at `?i. i<bound /\ (R:num->num) i=tag`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ASSUME (at `(minimal i. i<bound /\ (R:num->num) i=tag)=m`)] o
      GEN_REWRITE_RULE I [MINIMAL] o check (is_exists o concl)) THEN
    SUBGOAL_THEN (at `!i. i<bound /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))=tag <=> i=m`)
      (fun h->REWRITE_TAC[h;EXISTS_REFL;prove(`!m. (minimal i. i=m)=m`,
         GEN_TAC THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN BETA_TAC THEN MESON_TAC[LT_REFL])]) THEN
    X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(i<m)` MP_TAC THENL [ASM_MESON_TAC[];ASM_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LT_SUC_LE;LE_REFL]];
    SUBGOAL_THEN (at `~(?i. i<bound /\ FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))=tag)`)
       (fun th->REWRITE_TAC[th;ARITH]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE (at `~(0=tag)`)]]);;

(* Read the decoded matrix, transformed keys, seed and nonce directly from
   the architecture-neutral model's reached-attempt equation. *)
let mldsa_sign_wide_model declass signature sk mu rnd i =
  let args=[sk;mu;rnd] in
  let expand def generic xs=rhs(concl(REWR_CONV generic (list_mk_comb(rhs(concl def),xs)))) in
  let attained,(release,_)=dest_cond(expand declass mld_sign_declass (args@[i])) in
  let count=rand attained in
  let _,(candidate,_)=dest_cond(expand signature mld_sign_sig args) in
  let encoded=subst[i,mk_binop `(-):num->num->num` count `1`] candidate in
  let mat,s1,s2,t0,seed=match rev(snd(strip_comb release)) with
    | _::seed::_::t0::s2::s1::mat::_ -> mat,s1,s2,t0,seed
    | _ -> failwith "mld_sign_attempt_declass operands" in
  mat,s1,s2,t0,seed,release,encoded,count;;

let mldsa_sign_wide_reached bound tag width declass ok signature order =
  let sk=`sk:num->byte` and mu=`mu:num` and rnd=`rnd:num` and i=`i:num` in
  let args=[sk;mu;rnd] and n=mk_small_numeral in
  let _,_,_,_,_,release,encoded,count=mldsa_sign_wide_model declass signature sk mu rnd i in
  let d=list_mk_comb(lhs(concl declass),args) in
  let last=list_mk_comb(`rv32_mldsa_sign_last`,[n bound;n tag;d]) in
  let at=vsubst[last,`last:num`;count,`count:num`;release,`release:num#num#(num->int32)#(num->byte)`;
    d,`D:num->num#num#(num->int32)#(num->byte)`;list_mk_comb(lhs(concl ok),args),`ok:bool`;
    list_mk_comb(lhs(concl signature),args),`sigbytes:num->byte`;encoded,`encoded:num->byte`;
    n tag,`tag:num`;n(8*width),`bits:num`] in
  let prop vs tm=list_mk_forall(vs,at tm) in
  let count_th=prove(prop args `SUC last=count`,
    REPEAT GEN_TAC THEN REWRITE_TAC[mld_sign_nattempts;mld_sign_ok;GSYM ADD1;ARITH] THEN
    MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (mldsa_sign_wide_count bound tag)) THEN
    GEN_TAC THEN REWRITE_TAC[declass;mld_sign_declass;mld_sign_nattempts;mld_sign_ok;GSYM ADD1;ARITH] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_attempt_declass;mld_sign_rejn;mld_sign_attempt_rej;LET_DEF;LET_END_DEF]) in
  let reached=prove(prop (args@[i]) `i<=last ==> D i=(release:num#num#(num->int32)#(num->byte))`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[declass] THEN GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [mld_sign_declass] THEN
    ASM_SIMP_TAC[GSYM count_th;LT_SUC_LE]) in
  let final=prove(prop (args@[i]) `(i:num)=last /\ ok ==> sigbytes=(encoded:num->byte)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[signature;mld_sign_sig;GSYM ok;GSYM count_th;ARITH_RULE `SUC i-1=i`] THEN
    ASM_REWRITE_TAC[]) in
  let boundth=GEN_ALL(prove(mk_binop `(<=):num->num->bool` (lhs(concl(SPEC_ALL order))) (n tag),
    REWRITE_TAC[order] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]))) in
  let tag_th=prove(prop (args@[i]) `i<=last ==> FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))<=tag /\ FST(D i)<2 EXP bits`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(fun h->REWRITE_TAC[MATCH_MP (SPEC_ALL reached) h]) THEN
    REWRITE_TAC[mld_sign_attempt_declass;LET_DEF;LET_END_DEF;FST;SND;boundth] THEN
    W(fun (_,w)->MP_TAC(SPEC (rand(lhand w)) NUM_OF_BYTELIST_BOUND)) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ;ARITH_RULE(vsubst[n width,`width:num`;n(8*width),`bits:num`] `256 EXP width=2 EXP bits`)] THEN MESON_TAC[]) in
  count_th,reached,final,tag_th;;

let MLDSA_SIGN65_NATTEMPTS,MLDSA_SIGN65_REACHED_RELEASE,MLDSA_SIGN65_LAST_SIGNATURE,MLDSA_SIGN65_REACHED_TAG  = assuming_proofs (fun () ->
  mldsa_sign_wide_reached 13106 18 48 mld_sign_declass_65 mld_sign_ok_65 mld_sign_sig_65 MLDSA_SIGN65_REJECT_ORDER);;

let MLDSA_SIGN87_NATTEMPTS,MLDSA_SIGN87_REACHED_RELEASE,MLDSA_SIGN87_LAST_SIGNATURE,MLDSA_SIGN87_REACHED_TAG  = assuming_proofs (fun () ->
  mldsa_sign_wide_reached 9361 24 64 mld_sign_declass_87 mld_sign_ok_87 mld_sign_sig_87 MLDSA_SIGN87_REJECT_ORDER);;
