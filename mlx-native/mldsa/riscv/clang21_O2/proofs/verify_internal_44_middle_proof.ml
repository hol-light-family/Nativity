(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_middle_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_MIDDLE = prove
 (MLDSA_VERIFY_INTERNAL_44_MIDDLE_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let layout name th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
  let exec_call name args i =
    SUBGOAL_THEN (vsubst[state(i-1),`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b)
         (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
      ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REMOVE_THEN name (fun call -> FIRST_ASSUM(fun old ->
      let events = list_mk_icomb "read" [`events`;state(i-1)] in
      if is_eq(concl old) && lhs(concl old) = events
      then MP_TAC(REWRITE_RULE[old] (SPECL (events::args) call))
      else failwith "entering events")) THEN
    ASM_REWRITE_TAC(LET_DEF::LET_END_DEF::MAYCHANGE_REGS_PERMITTED_BY_ABI::norm) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int i) THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  layout "zntt" (SPECL [`sp:int32`;`pc:num`] MLDSA_VERIFY_INTERNAL_44_Z_NTT) THEN
  let mc_mf = [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
  and mf = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let fill = ASSUME `memset_full_contract mf ea el ev`
  and copy = ASSUME `memcpy_full_contract mc ea el ev` in
  let header = [`pc:num`;`sp:int32`] in
  layout "matrix" (SPECL (header @ [`pk:int32`;`rho:num`])
    (MATCH_MP (SPECL mc_mf MLDSA_VERIFY_INTERNAL_44_MATRIX) (CONJ copy fill))) THEN
  layout "challenge" (SPECL (header @ [`challenge:num`;`mc:int32`;`mr:int32`])
    (MATCH_MP (SPECL mf MLDSA_VERIFY_INTERNAL_44_CHALLENGE) fill)) THEN
  layout "cntt" (SPECL [`sp:int32`;`pc:num`] MLDSA_VERIFY_INTERNAL_44_CHALLENGE_NTT) THEN
  layout "rows" (SPECL (header @ [`pk:int32`;`sig:int32`;`rho:num`;`key:num->byte`;
    `mld_polyvec_map mld_poly_ntt z`;`mld_poly_ntt (mld_poly_challenge 39 32 challenge)`;`hb:num->byte`])
    (MATCH_MP (SPECL mf MLDSA_VERIFY_INTERNAL_44_ROWS) fill)) THEN
  META_EXISTS_TAC THEN GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN
  ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  exec_call "zntt" (`z:num->int32`::imports) 1 THEN
  exec_call "matrix" [`mr:int32`] 2 THEN
  exec_call "challenge" [] 3 THEN
  exec_call "cntt" (`mld_poly_challenge 39 32 challenge`::imports) 4 THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`read events s4`] MLDSA_VERIFY_INTERNAL_44_ROW_INIT) THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s5" THEN
  exec_call "rows" [`val(mc:int32)`;`val(mr:int32)`] 6 THEN
  RULE_ASSUM_TAC(REWRITE_RULE(map (fun n -> WORD_RULE (vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral(5072-n),`m:num`]
      `word_sub sp (word n):int32 = word_add (word_sub sp (word 5072)) (word m)`))
    [48;64;752])) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
  REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC));;
