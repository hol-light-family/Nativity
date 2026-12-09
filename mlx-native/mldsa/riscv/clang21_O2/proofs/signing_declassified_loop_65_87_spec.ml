(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_65_87_spec.ml";;

let rv32_mldsa_wide_loop_history = new_recursive_definition num_RECURSION
 `(rv32_mldsa_wide_loop_history l success pc sp delta D e 0 = e) /\
  (rv32_mldsa_wide_loop_history l success pc sp delta D e (SUC i) =
     APPEND (rv32_mldsa_wide_decision_events l pc sp i (~(FST(SND((D:num->num#num#(num->int32)#(num->byte)) i)) = (success:num))))
            (APPEND (delta i (D i)) (rv32_mldsa_wide_loop_history l success pc sp delta D e i)))`;;

let MLDSA_SIGN_WIDE_HISTORY_SUFFIX_STMT =
 `!l tag pc sp f D e i. rv32_mldsa_wide_loop_history l tag pc sp f D e i =
     APPEND (rv32_mldsa_wide_loop_history l tag pc sp f D [] i) e`;;

let MLDSA_SIGN_WIDE_HISTORY_SUFFIX = assume_spec MLDSA_SIGN_WIDE_HISTORY_SUFFIX_STMT;;

let mldsa_sign_wide_declassified_loop l bound tag declass ok declass_ok bounded =
  let n=mk_small_numeral in
  let d=list_mk_comb(lhs(concl declass),[`sk:num->byte`;`mu:num`;`rnd:num`]) in
  let at=vsubst[n l,`l:num`;n bound,`bound:num`;n tag,`tag:num`;d,`D:num->num#num#(num->int32)#(num->byte)`;
    list_mk_comb(lhs(concl ok),[`sk:num->byte`;`mu:num`;`rnd:num`]),`ok:bool`] in
  let last=REWRITE_RULE[ARITH;LET_DEF;LET_END_DEF] (SPECL[n bound;n tag;d] MLDSA_SIGN_LAST) in
  let goal=at `let last=rv32_mldsa_sign_last bound tag D in let h=rv32_mldsa_wide_loop_history l tag pc sp delta D e in
    aligned 16 sp /\ C ,, C = C /\ (rv32_mldsa_wide_retry_frame l) subsumed C /\
    (!i s s'. J (SUC i) s /\ rv32_mldsa_wide_retry_frame l s s' ==> J (SUC i) s') /\
    (!i. i<=last ==> ensures riscv
      (\s. rv32_mldsa_wide_loop_head l pc sp i (h i) s /\ J i s)
      (\s. rv32_mldsa_wide_loop_test l pc sp i (~(FST(SND(D i))=tag)) (APPEND (delta i (D i)) (h i)) s /\ J (SUC i) s) C)
    ==> ensures riscv (\s. rv32_mldsa_wide_loop_head l pc sp 0 e s /\ J 0 s)
                      (\s. rv32_mldsa_wide_loop_exit l pc sp (~ok) (h(SUC last)) s /\ J (SUC last) s) C` in
  let vars=[`pc:num`;`sp:int32`;`sk:num->byte`;`mu:num`;`rnd:num`;
    `delta:num->num#num#(num->int32)#(num->byte)->(32 address_uarch_event)list`;
    `e:(32 address_uarch_event)list`;`J:num->riscvstate->bool`;`C:riscvstate->riscvstate->bool`] in
  prove(list_mk_forall(vars,goal),
    REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN MAP_EVERY ASSUME_TAC (fst(chop_list 3 (CONJUNCTS last))) THEN
    MP_TAC(SPECL(map at [`pc:num`;`sp:int32`;`rv32_mldsa_sign_last bound tag D`;
       `\i. ~(FST(SND((D:num->num#num#(num->int32)#(num->byte)) i))=(tag:num))`;
       `\i:num. delta i ((D:num->num#num#(num->int32)#(num->byte)) i):(32 address_uarch_event)list`;
       `rv32_mldsa_wide_loop_history l tag pc sp delta D e:num->(32 address_uarch_event)list`;
       `J:num->riscvstate->bool`;`C:riscvstate->riscvstate->bool`]) bounded) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[rv32_mldsa_wide_loop_history;MLD_MAX_SIGNING_ATTEMPTS_CLAUSES];
      REWRITE_TAC[CONJUNCT1 rv32_mldsa_wide_loop_history;declass_ok]]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_DECLASSIFIED_LOOP  = assuming_proofs (fun () ->
  mldsa_sign_wide_declassified_loop 5 13106 18 mld_sign_declass_65 mld_sign_ok_65 MLDSA_SIGN65_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_BOUNDED_LOOP);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_DECLASSIFIED_LOOP  = assuming_proofs (fun () ->
  mldsa_sign_wide_declassified_loop 7 9361 24 mld_sign_declass_87 mld_sign_ok_87 MLDSA_SIGN87_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_BOUNDED_LOOP);;
