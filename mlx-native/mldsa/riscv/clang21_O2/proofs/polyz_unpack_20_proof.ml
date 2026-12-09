(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_20_spec.ml";;

let MLDSA_POLYZ20_BOUNDS = prove
 (MLDSA_POLYZ20_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_polyz20_events;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_POLYZ20_BRANCH = prove
 (MLDSA_POLYZ20_BRANCH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<128 ==> (5*i+2)+5<4294967296`] THEN ASM_ARITH_TAC);;

let MLDSA_POLYZ20_PREFIX = prove
 (MLDSA_POLYZ20_PREFIX_STMT,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < 2*i \/ j=2*i \/ j=2*i+1` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]);;

let MLDSA_POLYZ20_SUBROUTINE_FULL = prove
 (MLDSA_POLYZ20_SUBROUTINE_FULL_STMT,
  let exec = RISCV_MK_EXEC_RULE rv32_mldsa_polyz20_mc in
  let normalize = REWRITE_TAC[GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[ADD_CLAUSES] in
  let address p center stride k =
    let n = mk_small_numeral in
    let sign = if k<center then n (4294967296+k-center) else n(k-center) in
    let pre = vsubst[p,`p:int32`;n center,`c:num`;n stride,`step:num`;sign,`n:num`]
       `word_add (word_add p (word(step*i+c))) (word n):int32` in
    let post = vsubst[p,`p:int32`;n stride,`step:num`;n k,`k:num`]
       `word_add p (word(step*i+k)):int32` in
    let post = rhs(concl(REWRITE_CONV[ADD_CLAUSES] post)) in
    let neg = if k<center then [GSYM(WORD_REDUCE_CONV
      (mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(center-k)))))] else [] in
    let th = prove(mk_eq(pre,post),REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [th;REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th;
     (if k=center then REWRITE_RULE[WORD_ADD_0] th else th)] in
  let source = List.concat (map (address `a:int32` 2 5) (0--4))
  and dest = List.concat (map (address `d:int32` 0 8) [0;4]) in
  let second_store = WORD_RULE
    `word_add (word_add d (word(8*i))) (word 4):int32 =
      word_add d (word(8*i+4))` in
  let addresses = second_store :: (source @ dest @ [ARITH_RULE `4*(2*i+j) = 8*i + 4*j`]) in
  let divmod = prove
    (`!k. k<2 ==> (2*i+k) DIV 2 = i /\ (2*i+k) MOD 2 = k`,
     REPEAT STRIP_TAC THENL
      [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k:num`;
       MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  let trace = `\d a pc ra. CONS (EventJump(word(pc+124),ra:int32,T))
                     (ENUMERATEL 128 (mldsa_polyz20_events d a pc))` in
  EXISTS_TAC trace THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `128` `pc+12` `pc+124`
   `\i s. read RA s = ra /\ read A0 s = word_add d (word(8*i)) /\
          read A2 s = word_add a (word(5*i+2)) /\ read A1 s = word_add a (word 642) /\
          read A3 s = word 524288 /\
          (!j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\
          (!j. j<2*i ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyz_unpack_19 x j) /\
          read events s = APPEND (ENUMERATEL i (mldsa_polyz20_events d a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun k ->
      let j = mk_small_numeral k in
      SUBGOAL_THEN (vsubst[j,`k:num`]
       `read(memory :> bytes8(word_add a (word(5*i+k)))) s0 = (x:num->byte)(5*i+k)`)
       ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE(vsubst[j,`k:num`] `i<128 ==> 5*i+k<640`)];ALL_TAC])
      (0--4) THEN
    MAP_EVERY (fun k -> SUBGOAL_THEN
      (vsubst[mk_small_numeral k,`k:num`] `aligned 4 (word_add d (word(8*i+k)):int32)`)
      ASSUME_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
         CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC]) [0;4] THEN
    RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses)) THEN
    (let step n =
      RV32_IMAGE_STEPS_TAC exec [n] THEN RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses)) in
    MAP_EVERY step (1--28) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MLDSA_POLYZ20_BRANCH] THEN REPEAT CONJ_TAC THEN
    TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (W(fun (_,w) -> if type_of(lhs w) = `:int32` && not (can (find_term ((=) `x:num->byte`)) w) then CONV_TAC WORD_RULE else NO_TAC) THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ENUMERATEL_ADD1;mldsa_polyz20_events;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC] THEN
      normalize THEN ASM_REWRITE_TAC[second_store] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN

    GEN_REWRITE_TAC I [MLDSA_POLYZ20_PREFIX] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[mld_polyz_unpack_19] THEN
    SIMP_TAC[(CONV_RULE NUM_REDUCE_CONV (SPEC `0` divmod) |> REWRITE_RULE[ADD_CLAUSES]);
      divmod;ARITH;LET_DEF;LET_END_DEF] THEN REWRITE_TAC[ARITH_RULE `4*(2*i) = 8*i`;ARITH_RULE `4*(2*i+j) = 8*i+4*j`] THEN
    normalize THEN ASM_REWRITE_TAC[second_store] THEN REPEAT CONJ_TAC THEN  W(fun (_,w) ->
      let b = `x:num->byte` in
      let bytes = setify(find_terms(fun t -> is_comb t && rator t=b) w) in
      let vars = map (fun t -> genvar(type_of t)) bytes in
      if length bytes > 0 && is_eq w && not (can(find_term (fun t -> is_const t && name_of t = "read")) w) then ACCEPT_TAC(INST (zip bytes vars) (BITBLAST_RULE (subst (zip vars bytes) w))) else failwith "packed coefficient equality"));
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    EXISTS_TAC `CONS (EventJump(word(pc+124),ra:int32,T)) (ENUMERATEL 128 (mldsa_polyz20_events d a pc))` THEN
    REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC; MATCH_MP_TAC MLDSA_POLYZ20_BOUNDS THEN ARITH_TAC]]);;
