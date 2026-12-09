(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

let rv32_mldsa_sign_last = new_definition
 `rv32_mldsa_sign_last bound tag (D:num->num#num#(num->int32)#(num->byte)) =
   if ?i. i < bound /\ FST(SND(D i)) = tag
   then minimal i. i < bound /\ FST(SND(D i)) = tag
   else bound - 1`;;

let MLDSA_SIGN_LAST_STMT =
 `!bound tag D. 0 < bound ==>
    let last = rv32_mldsa_sign_last bound tag D in
    last < bound /\ (!i. i < last ==> ~(FST(SND(D i)) = tag)) /\
    (~(FST(SND(D last)) = tag) ==> SUC last = bound) /\
    (FST(SND(D last)) = tag <=> ?i. i < bound /\ FST(SND(D i)) = tag)`;;

let MLDSA_SIGN_LAST = assume_spec MLDSA_SIGN_LAST_STMT;;

let mldsa_sign_declass_ok bound tag declass ok =
  let inst = vsubst[mk_small_numeral bound,`bound:num`;mk_small_numeral tag,`tag:num`;
    lhs(concl declass),`D:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)`;
    lhs(concl ok),`ok:(num->byte)->num->num->bool`] in
  prove(inst `!(sk:num->byte) (mu:num) (rnd:num). FST(SND(D sk mu rnd (rv32_mldsa_sign_last bound tag (D sk mu rnd)))) = tag <=>
                      ok sk mu rnd`,
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL (map inst [`bound:num`;`tag:num`;`D (sk:num->byte) (mu:num) (rnd:num):num->num#num#(num->int32)#(num->byte)`])
      MLDSA_SIGN_LAST) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)]) THEN
    REWRITE_TAC[declass;ok;mld_sign_declass;mld_sign_nattempts;mld_sign_ok] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[prove
     (`!c d (x:num->int32) (y:num->byte).
        FST(SND(if c then d else 0,0,x,y)) = if c then FST(SND d) else 0`,
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[FST;SND]);
      mld_sign_attempt_declass;mld_sign_rejn;mld_sign_attempt_rej] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST;SND] THEN
    REWRITE_TAC[MESON[ARITH_RULE (inst `~(0=tag)`)] (inst
     `(if i < (if b then j+1 else N) then r else 0) = tag <=>
       (if b then i < j+1 else i < N) /\ r = tag`)] THEN
    MATCH_ACCEPT_TAC (GSYM(SPEC_ALL MLDSA_SIGN44_REACHED)));;

let MLDSA_SIGN65_DECLASS_OK  = assuming_proofs (fun () ->
  mldsa_sign_declass_ok 13106 18 mld_sign_declass_65 mld_sign_ok_65);;

let MLDSA_SIGN87_DECLASS_OK  = assuming_proofs (fun () ->
  mldsa_sign_declass_ok 9361 24 mld_sign_declass_87 mld_sign_ok_87);;
