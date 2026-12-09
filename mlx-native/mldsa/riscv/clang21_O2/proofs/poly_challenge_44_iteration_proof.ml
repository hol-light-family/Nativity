(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_iteration_spec.ml";;

let MLDSA44_CHALLENGE_ITERATION = prove
 (MLDSA44_CHALLENGE_ITERATION_STMT,
  let exec = MLDSA44_CHALLENGE_EXEC in
  let buf = `word_add sp (word 224):int32` in
  let state n = mk_var("s"^string_of_int n,`:riscvstate`) in
  let events n = mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state n) in
  let snap n th =
    FIRST_ASSUM(fun ev ->
      if not(is_eq(concl ev) && lhs(concl ev)=events n) then failwith "events";
      MP_TAC(REWRITE_RULE[ev] th)) in
  let simp = [KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let install name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let stored = prove
   (`!read_coeff output picked limit sign.
     (read_coeff:num->int32) picked = sign /\
     (~(picked=limit) ==> read_coeff limit = output picked) /\
     (!i. i<256 /\ ~(i=picked) /\ ~(i=limit) ==> read_coeff i = output i)
     ==> !i. i<256 ==> read_coeff i =
        if i=picked then sign else if i=limit then output picked else output i`,
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]) in
  let run =
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  TRY (MP_TAC (SPECL [`pc:num`;`sp:int32`] MLDSA44_CHALLENGE_REFILL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISCH_THEN(install "refill")) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun digit ->
  REWRITE_TAC(mldsa_rv32_challenge44_frame::simp) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  (FIRST_ASSUM(fun th -> if concl th=`pos=136` then ALL_TAC else failwith "full cursor") THEN
   REMOVE_THEN "refill" (MP_TAC o REWRITE_RULE simp o SPECL
     [`e:(32 address_uarch_event)list`;`oldstate:1600 word`;`mc:num`;`mf:num`;`rb:num`]) THEN
   ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1"
   ORELSE
   (MP_TAC(SPECL [`pc:num`;`e:(32 address_uarch_event)list`;`pos:num`] MLDSA44_CHALLENGE_BUFFER_AVAILABLE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1")) THEN
  W(fun (asl,_) ->
    let full = exists (fun (_,th)->concl th=`pos=136`) asl in
    let cursor = if full then `0` else `pos:num` in
    let valbuf = if full then `val(keccak_f1600 oldstate) MOD 2 EXP 1088` else `buffer:num` in
    SUBGOAL_THEN (vsubst[cursor,`cursor:num`] `cursor<136`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[buf,`buf:int32`;cursor,`cursor:num`]
      `read(memory :> bytes8(word_add buf (word cursor))) s1 = candidate`) ASSUME_TAC THENL
     [MP_TAC(SPECL [buf;`136`;valbuf;cursor;state 1] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[digit]; ALL_TAC] THEN
    snap 1 (SPECL [`pc:num`;events 1;buf;cursor;`limit:num`;`candidate:byte`] MLDSA44_CHALLENGE_PROBE) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s2") THEN
  W(fun (asl,_) ->
   if not(exists (fun (_,th)->concl th=`val(candidate:byte)<=limit`) asl) then ALL_TAC else
    SUBGOAL_THEN `val(candidate:byte)<256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `candidate:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
    SUBGOAL_THEN `4*val(candidate:byte)+4<=1024 /\ 4*limit+4<=1024` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `read(memory :> bytes32(word_add poly (word(4*val(candidate:byte))))) s2 = coeffs(val candidate) /\
      (!i. i<256 /\ ~(i=val candidate) /\ ~(i=limit) ==>
           read(memory :> bytes32(word_add poly (word(4*i)))) s2 = coeffs i)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    snap 2 (SPECL [`pc:num`;events 2;`poly:int32`;`val(candidate:byte)`;`limit:num`;
      `lo:int32`;`hi:int32`;`(coeffs:num->int32)(val(candidate:byte))`;`coeffs:num->int32`]
      MLDSA44_CHALLENGE_ACCEPT) THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_zx]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s3") THEN
  W(fun (_,w) -> RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (rand w)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[ADD_ASSOC;WORD_ADD_0;mldsa_rv32_challenge44_bounds] THEN
  REPEAT CONJ_TAC THEN
  TRY (MATCH_MP_TAC (BETA_RULE (SPECL
    [`\i. read(memory :> bytes32(word_add poly (word(4*i)))) (s3:riscvstate)`;
     `coeffs:num->int32`;`val(candidate:byte)`;`limit:num`;
     `if bit 0 (lo:int32) then word_neg(word 1) else word 1:int32`] stored)) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY (ABBREV_TAC `picked = val(candidate:byte)` THEN MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
  TRY (ABBREV_TAC `picked = val(candidate:byte)` THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (poly:int32,1024) (word(pc + load1),load1_size)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `pos=136` THEN ASM_CASES_TAC `val(candidate:byte)<=limit` THEN run);;
