(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/montgomery.ml";;
needs "mlkem/riscv/lib/basemul_spec.ml";;

let RV32_BASEMUL_MONT = REWRITE_RULE[WORD_RULE
  `word_mul x (word 1):int32 = x /\ word_mul (word 1) x = x`]
  (SPECL [`word 1:int32`;`v:int32`] RV32_MONT_PRODUCT);;

let RV32_BASEMUL_CONG_TAC k =
  ASSUM_LIST(fun ths -> W(fun (_,w) ->
    let tm = rand(rand(lhand(rator w))) in
    let product = WEAKEN_INTCONG_RULE (num 3329) (GEN_CONGBOUND_RULE ths tm) in
    let mont = MATCH_MP CONGBOUND_MONTRED_SCALAR product in
    MP_TAC(CONJUNCT1(MP mont (EQT_ELIM(INT_REDUCE_CONV(lhand(concl mont)))))))) THEN
  REWRITE_TAC[rv32_basemul_sum; (match k with 2 -> ISUM_LT_2 | 3 -> ISUM_LT_3 | _ -> ISUM_LT_4)] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV THENC ONCE_DEPTH_CONV INVERSE_MOD_CONV) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING;;
