(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/cbd_coeff.ml";;
needs "mlkem/riscv/lib/random_wrapper.ml";;

let rv32_cbd_unrolled_group exec segment eta cols nbytes mask start branch =
  let code=exec ("mlkem_poly_cbd"^string_of_int eta) in
  let at = vsubst[segment,`seg:byte list`] o vsubst(map (fun (v,i) -> mk_small_numeral i,mk_var(v,`:num`))
    ["eta",eta;"cols",cols;"nbytes",nbytes;"mask",mask;"start",start;"branch",branch;
     "outshift",cols;"inshift",5-nbytes;"outstep",3*cols;"instep",5]) in
  let stmt = at
   `?f. !e (r:int32) (a:int32) (b:num->byte) pc.
     aligned 2 r /\ nonoverlapping (r,2*cols) (word pc,libmlkem_size)
     ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc+load1)) (seg:byte list) /\
           read PC s = word(pc+start) /\ read A1 s = word_add a (word inshift) /\
           read A2 s = word_add r (word outshift) /\ read A3 s = word mask /\
           (!j. j < nbytes ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
           read events s = e)
      (\s. read PC s = word(pc+branch) /\ read A1 s = word_add a (word instep) /\
           read A2 s = word_add r (word outstep) /\
           (!i. i < cols ==> read(memory :> bytes16(word_add r (word(2*i)))) s =
                              rv32_cbd_coeff eta b i) /\
           (?es. read events s = APPEND es e /\ es = f r a /\
                 memaccess_inbounds es [a,nbytes] [r,2*cols]))
      (MAYCHANGE [PC; A1; A2; A4; A5; A6; A7; T0; T1; T2; T3; T4] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(r,2*cols)])` in
  prove(stmt,
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o
      REWRITE_RULE[WORD_ADD_0] o CONV_RULE EXPAND_CASES_CONV o
      check (can (term_match [] `!j. j < n ==> read(memory :> bytes8(word_add a (word j))) s = b j`) o concl)) THEN
    RV32_IMAGE_STEPS_TAC code (1--((branch-start)/4)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC EXPAND_CASES_CONV THEN
      REWRITE_TAC[rv32_cbd_coeff; LET_DEF; LET_END_DEF; NSUM_LT_2; NSUM_LT_3] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0; WORD_ADD; WORD_BITVAL] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      W(fun (_,w) -> let _,b = dest_exists w in
        EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
                   (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND] THEN CONJ_TAC THENL [UNIFY_REFL_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]]);;

let rv32_cbd_unrolled_loop make_exec segment eta c n group start branch =
  let count = 256/c and mask = if eta=3 then 0x249249 else 0x55555555 in
  let t = vsubst(map (fun (v,i) -> mk_small_numeral i,mk_var(v,`:num`))
    ["eta",eta;"c",c;"n",n;"rounds",count;"nbytes",n*count;"shift",5-n;"mask",mask;
     "entry",start-20;"start",start;"branch",branch;"exitpc",branch+4;"finish",512+c]) in
  let exec = make_exec("mlkem_poly_cbd"^string_of_int eta) in
  let step = t `\i. CONS (EventJump(word(pc+branch),word(if i+1 < rounds then pc+start else pc+exitpc):int32,
                                      (i+1 < rounds)))
                  (f (word_add r (word(2*c*i)):int32) (word_add a (word(n*i)):int32))` in
  let claim = rv32_cbd_machine_stmt segment eta in
  let at = subst [step,`iteration:num->(32 address_uarch_event)list`] o t in
  let trace = list_mk_abs([`r:int32`;`a:int32`;`pc:num`;`ra:int32`],at
   `CONS (EventJump(word(pc+exitpc),ra:int32,T)) (ENUMERATEL rounds iteration)`) in
  let inv = at
   `\i s. read A0 s = word_add r (word finish) /\ read RA s = ra /\
          read A1 s = word_add a (word(n*i+shift)) /\ read A2 s = word_add r (word(2*c*i+c)) /\
          read A3 s = word mask /\
          (!j. j < nbytes ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
          (!j. j < c*i ==> read(memory :> bytes16(word_add r (word(2*j)))) s = rv32_cbd_coeff eta b j) /\
          read events s = APPEND (ENUMERATEL i iteration) e /\
          memaccess_inbounds (ENUMERATEL i iteration) [a,nbytes] [r,512]` in
  let addr = t `word_add r (word(2*c*i)):int32` and src = t `word_add a (word(n*i)):int32` in
  let shift = t `\j. (b:num->byte)(n*i+j)` in
  let norm = REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] in
  let branch_test = prove(t
     `!r:int32 i. i < rounds ==> (~(word_add r (word(2*c*i+3*c)) = word_add r (word finish)) <=> i+1 < rounds)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ; GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE(t `i < rounds ==> 2*c*i+3*c < 2 EXP 32`)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC) in
  prove(claim,
    X_CHOOSE_THEN `f:int32->int32->(32 address_uarch_event)list` (LABEL_TAC "group") group THEN
    EXISTS_TAC trace THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC (mk_small_numeral count) (t `pc+start`) (t `pc+exitpc`) inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ENUMERATEL; APPEND; CONJUNCT1 LT; memaccess_inbounds_def; ALL] THEN
      CONV_TAC NUM_REDUCE_CONV;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      USE_THEN "group" (MP_TAC o SPECL[`read events s0`;addr;src;shift;`pc:num`]) THEN
      ANTS_TAC THENL [CONJ_TAC THENL
         [ASM_SIMP_TAC[ALIGNED_WORD_ADD_EQ; ALIGNED_WORD; DIMINDEX_32;
                       DIVIDES_RMUL; DIVIDES_REFL] THEN CONV_TAC NUM_DIVIDES_CONV;
          NONOVERLAPPING_TAC]; ALL_TAC] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
      SUBGOAL_THEN (t `!j. j < n ==> read(memory :> bytes8(word_add a (word(n*i+j)))) s0 = b(n*i+j)`)
        ASSUME_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
      RULE_ASSUM_TAC norm THEN RV32_IMAGE_STEPS_TAC exec [2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CONV_RULE(DEPTH_CONV NUM_MULT_CONV) branch_test] THEN
      REPEAT CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[];
        REPEAT AP_TERM_TAC THEN ARITH_TAC;
        REPEAT AP_TERM_TAC THEN ARITH_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC (t `j < c*i`) THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN (t `c*i+(j-c*i)=j /\ 2*c*i+2*(j-c*i)=2*j /\ j-c*i < c`)
         STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        FIRST_ASSUM (fun th -> let q = SPEC (t `j-c*i`) th in
          if lhand(concl q) = t `j-c*i < c` then MP_TAC q else failwith "group output") THEN
        REWRITE_TAC[MATCH_MP (SPECL [t `eta:num`;t `c:num`;t `n:num`;`b:num->byte`;
                                      `i:num`;t `j-c*i`] RV32_CBD_COEFF_SHIFT)
                             (ARITH_RULE(t `2*eta*c = 8*n`))] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; APPEND] THEN
        COND_CASES_TAC THEN REWRITE_TAC[];
        REWRITE_TAC[ENUMERATEL_ADD1; MEMACCESS_INBOUNDS_APPEND] THEN ASM_REWRITE_TAC[] THEN
        DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM (MATCH_ACCEPT_TAC o CONV_RULE(DEPTH_CONV NUM_MULT_CONV) o check(is_forall o concl));
        ALL_TAC] THEN
      W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
      REWRITE_TAC[APPEND] THEN ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN ASM_REWRITE_TAC[] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;
