(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_44_spec.ml";;

let MLDSA_SIGN44_REJECT_ORDER  =
  let z=ISPECL [`P:num->bool`;`\i:num. i`;`miss:num`] (mldsa_sign_first_check 4)
  and w=ISPECL [`P:num->bool`;`(+)(4):num->num`;`miss:num`] (mldsa_sign_first_check 8) in
  let th=REWR_CONV mld_sign_rej
    `mld_sign_rej 4 4 130994 95154 95232 80 mld_polyvec_make_hint_88 z r0 ct0 x w1` in
  GEN_ALL(CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
    (REWRITE_RULE[LET_DEF;LET_END_DEF;ARITH;BETA_RULE z;w] th));;

let MLDSA_SIGN44_REACHED_CHECKS  =
  map mldsa_sign44_reached_checks (0--13);;

let MLDSA_SIGN44_TAG_BOUND = prove
 (MLDSA_SIGN44_TAG_BOUND_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLDSA_SIGN44_REJECT_ORDER] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH]));;
