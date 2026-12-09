(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_44_spec.ml";;

let mldsa_sign_wide_reject_order l k zbound rbound cap =
  let n=mk_small_numeral in
  let at=vsubst[n l,`l:num`;n k,`k:num`;n zbound,`zbound:num`;n rbound,`rbound:num`;n cap,`cap:num`] in
  let z=ISPECL [`P:num->bool`;`\i:num. i`;`miss:num`] (mldsa_sign_first_check l)
  and w=ISPECL [`P:num->bool`;mk_comb(`(+):num->num->num`,n l);`miss:num`] (mldsa_sign_first_check (2*k)) in
  let th=REWR_CONV mld_sign_rej (at `mld_sign_rej k l zbound rbound 261888 cap mld_polyvec_make_hint_32 z r0 ct0 x w1`) in
  GEN_ALL(CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (REWRITE_RULE[LET_DEF;LET_END_DEF;ARITH;BETA_RULE z;w] th));;

let mldsa_sign_wide_reached_checks l k zbound rbound cap order tag =
  let n=mk_small_numeral and eq=SPEC_ALL order in
  let norm f row bound=vsubst[f,`f:num->num->int32`;n row,`row:num`;n bound,`bound:num`]
    `mld_poly_chknorm ((f:num->num->int32) row) (word bound)=word 0` in
  let ngates=l+2*k in
  let test g=if g<l then norm `z:num->num->int32` g zbound else
    if (g-l) mod 2=0 then norm `r0:num->num->int32` ((g-l)/2) rbound
    else norm `ct0:num->num->int32` ((g-l)/2) 261888 in
  let checks=map (fun g->if g=tag then mk_neg(test g) else test g) (0--(min tag (ngates-1))) in
  let fit=vsubst[n(256*k),`coeffs:num`;n cap,`cap:num`] `mld_hint_count (mld_polyvec_make_hint_32 x w1) coeffs<=cap` in
  let out=list_mk_conj(checks @ if tag<ngates then [] else [if tag=ngates+1 then fit else mk_neg fit]) in
  let goal=mk_imp(mk_eq(lhs(concl eq),n tag),out) in
  GEN_ALL(prove(goal,REWRITE_TAC[eq] THEN
    REPEAT(FIRST [DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN NO_TAC;
                  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]]) THEN ASM_REWRITE_TAC[GSYM NOT_LT]));;

let MLDSA_SIGN65_REJECT_ORDER  = assuming_proofs (fun () ->
  mldsa_sign_wide_reject_order 5 6 524092 261692 55);;

let MLDSA_SIGN65_REACHED_CHECKS  = assuming_proofs (fun () ->
  map (mldsa_sign_wide_reached_checks 5 6 524092 261692 55 MLDSA_SIGN65_REJECT_ORDER) (0--18));;

let MLDSA_SIGN87_REJECT_ORDER  = assuming_proofs (fun () ->
  mldsa_sign_wide_reject_order 7 8 524168 261768 75);;

let MLDSA_SIGN87_REACHED_CHECKS  = assuming_proofs (fun () ->
  map (mldsa_sign_wide_reached_checks 7 8 524168 261768 75 MLDSA_SIGN87_REJECT_ORDER) (0--24));;
