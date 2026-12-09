(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* Expand the two bounded minima in the shared rejection model. This
   leaves each norm after the first failed check unevaluated. *)
let mldsa_sign_first_check bound =
  let n=mk_small_numeral and pred=`P:num->bool` and f=`f:num->num` in
  let guard i=mk_comb(pred,n i) in
  let rhs=itlist (fun i a->mk_cond(guard i,mk_comb(f,n i),a)) (0--(bound-1)) `miss:num` in
  let lhs=vsubst[n bound,`b:num`] `if ?i. i<b /\ P i then (f:num->num)(minimal i. i<b /\ P i) else miss` in
  let rec decide i=if i=bound then ASM_REWRITE_TAC[] else
    ASM_CASES_TAC(guard i) THENL
     [ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN
      BETA_TAC THEN CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN ASM_REWRITE_TAC[ARITH];
      decide(i+1)] in
  prove(list_mk_forall([pred;f;`miss:num`],mk_eq(lhs,rhs)),
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
      [MESON[] `(?i. i<b /\ P i) <=> ~(!i. i<b ==> ~P i)`] THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN decide 0);;

let MLDSA_SIGN44_REJECT_ORDER  = assuming_proofs (fun () ->
  let z=ISPECL [`P:num->bool`;`\i:num. i`;`miss:num`] (mldsa_sign_first_check 4)
  and w=ISPECL [`P:num->bool`;`(+)(4):num->num`;`miss:num`] (mldsa_sign_first_check 8) in
  let th=REWR_CONV mld_sign_rej
    `mld_sign_rej 4 4 130994 95154 95232 80 mld_polyvec_make_hint_88 z r0 ct0 x w1` in
  GEN_ALL(CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
    (REWRITE_RULE[LET_DEF;LET_END_DEF;ARITH;BETA_RULE z;w] th)));;

let mldsa_sign44_reached_checks tag =
  let eq=SPEC_ALL MLDSA_SIGN44_REJECT_ORDER in
  let low i=el i [`mld_poly_chknorm (z (row:num)) (word 130994)=word 0`;
    `mld_poly_chknorm (r0 (row:num)) (word 95154)=word 0`;`mld_poly_chknorm (ct0 (row:num)) (word 95232)=word 0`] in
  let checks=map (fun j->let row,expr=if j<4 then j,low 0 else (j-4)/2,low (1+j mod 2) in
    let t=vsubst[mk_small_numeral row,`row:num`] expr in if j=tag then mk_neg t else t) (0--(min tag 11)) in
  let fit=`mld_hint_count (mld_polyvec_make_hint_88 x w1) 1024<=80` in
  let out=list_mk_conj (checks @ if tag<12 then [] else [if tag=13 then fit else mk_neg fit]) in
  let goal=mk_imp(mk_eq(lhs(concl eq),mk_small_numeral tag),out) in
  GEN_ALL(prove(goal,REWRITE_TAC[eq] THEN
    REPEAT(FIRST [DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN NO_TAC;
                  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]]) THEN ASM_REWRITE_TAC[GSYM NOT_LT]));;

let MLDSA_SIGN44_REACHED_CHECKS  = assuming_proofs (fun () ->
  map mldsa_sign44_reached_checks (0--13));;

let MLDSA_SIGN44_TAG_BOUND_STMT =
 `!z r0 ct0 x w1. mld_sign_rej 4 4 130994 95154 95232 80 mld_polyvec_make_hint_88 z r0 ct0 x w1<=13`;;

let MLDSA_SIGN44_TAG_BOUND = assume_spec MLDSA_SIGN44_TAG_BOUND_STMT;;
