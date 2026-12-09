(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_mu_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU = prove
 (MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let layout th name = MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN(witness name)] in
  let trlen = prove(`!b. LENGTH(mldsa_h b 64) = 64`,REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ]) in
  let apply name args n =
    USE_THEN name (fun th -> FIRST_ASSUM(fun h ->
      if is_eq(concl h) && lhs(concl h) = hd args
      then MP_TAC(REWRITE_RULE[h] (SPECL args th)) else failwith "incoming events")) THEN
    REWRITE_TAC[trlen;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "pk" (MATCH_MP (SPEC_ALL MLDSA_VERIFY_INTERNAL_44_HASH_PK) h) THEN
    LABEL_TAC "mu" (MATCH_MP (SPEC_ALL MLDSA_VERIFY_INTERNAL_44_HASH_MU) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "pk" (fun th -> layout (SPECL [`pc:num`;`sp:int32`;`pk:int32`] th) "pk") THEN
  REMOVE_THEN "mu" (fun th -> layout (SPECL [`pc:num`;`sp:int32`;`prefix:int32`;`n:num`;`message:int32`;
      `m:num`;`cp:int32`;`rb:int32`] th) "mu") THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  apply "pk" [`read events s0`;`pubkey:byte list`;`cp:int32`;`rb:int32`] 1 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  apply "mu" [`read events s1`;`mldsa_h pubkey 64`;`p:byte list`;`msg:byte list`] 2 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 320):int32 = word_add (word_sub sp (word 576)) (word 256)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
