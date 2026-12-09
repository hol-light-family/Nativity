(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyt1_unpack_spec.ml";;
needs "lib/riscv/image_lift.ml";;

let MLDSA_POLYT1_UNPACK_BOUNDS = prove
 (MLDSA_POLYT1_UNPACK_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_polyt1_unpack_events;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_POLYT1_UNPACK_BRANCH = prove
 (MLDSA_POLYT1_UNPACK_BRANCH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<64 ==> (16*i+8)+16<4294967296`] THEN ASM_ARITH_TAC);;

let MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec = MLDSA_SIGNING_EXEC "verify_polyt1_unpack" (layout_range "mldsa_polyt1_unpack") in
  let address p center stride k =
    let n = mk_small_numeral in
    let offset = if k<center then 4294967296+k-center else k-center in
    let oldaddr = vsubst[p,`p:int32`;n center,`center:num`;n stride,`stride:num`;n offset,`off:num`]
        `word_add (word_add p (word(stride*i+center))) (word off):int32` in
    let addr = vsubst[p,`p:int32`;n stride,`stride:num`;n k,`k:num`]
        `word_add p (word(stride*i+k)):int32` in
    let neg = if k<center then [GSYM(WORD_REDUCE_CONV
      (mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(center-k)))))] else [] in
    let th = prove(mk_eq(oldaddr,addr), REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [th; REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th;
     (if k=center then REWRITE_RULE[WORD_ADD_0] th else th)] in
  let addresses = List.concat(map (address `a:int32` 2 5) (0--4) @
                              map (address `d:int32` 8 16) [0;4;8;12]) in
  let divmod = prove
   (`!k. k<4 ==> (4*i+k) DIV 4 = i /\ (4*i+k) MOD 4 = k`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  EXISTS_TAC `\d a pc ra. CONS (EventJump(word(pc+0x7990),ra:int32,T))
                                (ENUMERATEL 64 (mldsa_polyt1_unpack_events d a pc))` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  W(fun (_,g) -> let s,pre=dest_abs(el 1(snd(strip_comb g))) in
    let load=`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
    MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `64` `pc+0x791c` `pc+0x7990`
    `\i s. read RA s = ra /\ read A2 s = word_add d (word(16*i+8)) /\
           read A1 s = word_add a (word(5*i+2)) /\ read A0 s = word_add d (word 1032) /\
           (!j. j<320 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\
           (!j. j<4*i ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyt1_unpack x j) /\
           read events s = APPEND (ENUMERATEL i (mldsa_polyt1_unpack_events d a pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun k -> let n = mk_small_numeral k in
      SUBGOAL_THEN (vsubst[n,`k:num`]
        `read(memory :> bytes8(word_add a (word(5*i+k)))) s0 = (x:num->byte)(5*i+k)`)
        ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE(vsubst[n,`k:num`] `i<64 ==> 5*i+k<320`)];ALL_TAC])
      (0--4) THEN
    MAP_EVERY (fun k -> SUBGOAL_THEN (vsubst[mk_small_numeral k,`k:num`]
        `aligned 4 (word_add d (word(16*i+k)):int32)`) ASSUME_TAC THENL
       [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC]) [0;4;8;12] THEN
    RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses)) THEN
    MAP_EVERY (fun step -> RV32_IMAGE_STEPS_TAC exec [step] THEN
      RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses))) (1--29) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MLDSA_POLYT1_UNPACK_BRANCH] THEN REPEAT CONJ_TAC THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY(REWRITE_TAC[ENUMERATEL_ADD1;mldsa_polyt1_unpack_events;LET_DEF;LET_END_DEF;
         APPEND;GSYM APPEND_ASSOC;ADD_CLAUSES] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
         ASM_REWRITE_TAC[ADD_CLAUSES] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    GEN_REWRITE_TAC I [MLDSA_POLYZ44_PREFIX] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[mld_polyt1_unpack] THEN
    SIMP_TAC[(CONV_RULE NUM_REDUCE_CONV (SPEC `0` divmod) |> REWRITE_RULE[ADD_CLAUSES]);
      divmod;ARITH;LET_DEF;LET_END_DEF;ARITH_RULE `4*(4*i+j) = 16*i+4*j`;
      ARITH_RULE `4*(4*i) = 16*i`;ADD_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN W(fun (_,w) ->
      let bytes = setify(find_terms(fun t -> is_comb t && rator t=`x:num->byte`) w) in
      let vars = map (fun t -> genvar(type_of t)) bytes in
      ACCEPT_TAC(INST (zip bytes vars) (BITBLAST_RULE (subst (zip vars bytes) w))));
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND] THEN
    GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC MLDSA_POLYT1_UNPACK_BOUNDS THEN ARITH_TAC]]);;
