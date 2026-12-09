(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW = prove
 (MLDSA_VERIFY_INTERNAL_44_ROW_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let matrix = `mld_polyvec_matrix_expand 4 rho` in
  let dot = `mld_polyvec_pointwise_acc_montgomery 4
    (\j. mld_polyvec_matrix_expand 4 rho ((256*4)*row+j)) zhat` in
  let stack32 = WORD_RULE
    `word_sub sp (word 32):int32 = word_add (word_sub sp (word 48)) (word 16)` in
  let x = subst [dot,`row_dot:num->int32`]
    `mld_poly_caddq (mld_poly_invntt_tomont (mld_poly_reduce
       (mld_poly_sub row_dot
          (mld_poly_pointwise_montgomery
            (mld_poly_ntt (mld_poly_shiftl (mld_polyt1_unpack (\j. key(32+320*row+j))))) cphat))))` in
  let y = `mld_unpack_hints 80 hb row` in
  let choose n th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN ((NONOVERLAPPING_TAC THEN NO_TAC) ORELSE W(fun (_,g) -> print_term g;failwith n));
      DISCH_THEN(X_CHOOSE_THEN (mk_var(n,`:(32 address_uarch_event)list`)) (LABEL_TAC n))] in
  let apply name state args next =
    SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr)`)
      ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[] ;ALL_TAC] THEN
    REMOVE_THEN name (fun call ->
      let events = list_mk_icomb "read" [`events`;state] in
      FIRST_ASSUM (fun th -> if is_eq(concl th) && lhs(concl th)=events then
        MP_TAC(REWRITE_RULE[th] (SPECL (events::args) call)) else failwith "entering events")) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI;
      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    RISCV_BIGSTEP_TAC exec next THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC]) THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
      then ALL_TAC else ASM_SIMP_TAC[ARITH_RULE `row<4 /\ j<320 ==> (32+320*row)+j<1312`;
        GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC;
        mld_polyvec_matrix_pointwise_montgomery;MLD_POLYVEC_COEFF]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  let layout th = SPECL [`pc:num`;`sp:int32`] th in
  choose "dot" (SPEC `row:num` (layout MLDSA_VERIFY_INTERNAL_44_ROW_DOT)) THEN
  choose "arithmetic" (SPECL [`pk:int32`;`row:num`] (layout MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC)) THEN
  let decode = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
    MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS) (ASSUME `memset_full_contract mf ea el ev`) in
  choose "hints" (SPECL [`sig:int32`;`row:num`;`hb:num->byte`] (layout decode)) THEN
  choose "pack" (SPECL [`d:int32`;x;y;`row:num`] (layout MLDSA_VERIFY_INTERNAL_44_PACK_ROW)) THEN
  ASM_CASES_TAC `mld_unpack_hints_ret 80 4 hb row = word 0` THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC]) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  let imports = [`mc:num`;`val(mf:int32)`;`mr:num`] in
  apply "dot" `s0:riscvstate` ([matrix;`zhat:num->int32`] @ imports) "s1" THEN
  apply "arithmetic" `s1:riscvstate` ([`key:num->byte`;dot;`cphat:num->int32`] @ imports) "s2" THEN
  apply "hints" `s2:riscvstate` [`mc:num`;`mr:num`] "s3" THEN
  W(fun (asl,_) ->
    if exists(fun (_,th) -> concl th = `mld_unpack_hints_ret 80 4 hb row = word 0`) asl
    then apply "pack" `s3:riscvstate` imports "s4" else ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[stack32]) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[mld_verify_w1;mld_polyvec_matrix_pointwise_montgomery;
    GSYM APPEND_ASSOC;APPEND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[mld_verify_w1;ADD_ASSOC]));;
