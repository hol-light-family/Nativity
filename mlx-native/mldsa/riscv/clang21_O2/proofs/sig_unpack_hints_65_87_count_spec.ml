(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_hints.ml";;

let MLDSA_HINT_COUNT_ERROR_STMT =
 `!omega rows b row.
     omega < val(b(omega+row)) \/ val(b(omega+row)) < mld_hints_start omega b row
     ==> mld_unpack_hints_ret omega rows b row = word 4294967295`;;

let MLDSA_HINT_COUNT_ERROR = assume_spec MLDSA_HINT_COUNT_ERROR_STMT;;

(* The row-zero branch follows ADDI base setup at 65 and LUI/ADD at 87.
   In both routines the two count errors share the same ABI return. *)
let MLDSA_HINT_COUNT65_EXEC =
  MLDSA_SIGNING_EXEC "hint_count_reject_65" (layout_range "mldsa65_sig_unpack_hints");;

let MLDSA_HINT_COUNT87_EXEC =
  MLDSA_SIGNING_EXEC "hint_count_reject_87" (layout_range "mldsa87_sig_unpack_hints");;

let mldsa_sig_unpack_hints_count_reject exec rows omega hint_base entry row_branch =
  let n = mk_small_numeral in
  let at = vsubst [n rows,`rows:num`;n omega,`omega:num`;
                   n (hint_base+omega),`countoff:num`;n entry,`entry:num`] in
  let dispatch = (row_branch-entry)/4+1 in
  prove
 (at `!row. row<rows ==> !sig pc stackpointer ra over.
    aligned 4096 (word pc:int32) /\ aligned 16 stackpointer /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub stackpointer (word 32),32))
        [(word pc,libmldsa_size);(word_add sig (word countoff),rows)]
    ==> ?delta. !e h b mc mf mr.
    nonoverlapping (word_sub stackpointer (word 32),32) (h,1024) /\
    (over <=> omega < val(b(omega+row))) /\ (over \/ val(b(omega+row)) < mld_hints_start omega b row)
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
          C_ARGUMENTS [h;sig;word row] s /\
          (!k. k<rows ==> read(memory :> bytes8(word_add sig (word(countoff+k)))) s = b(omega+k)) /\
          read events s = e)
     (\s. read PC s = ra /\ C_RETURN s = word 4294967295 /\
          C_RETURN s = mld_unpack_hints_ret omega rows b row /\ read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word countoff),rows;word_sub stackpointer (word 32),32]
                                   [word_sub stackpointer (word 32),32])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`,
  let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
  let branch = RULE_ASSUM_TAC(REWRITE_RULE[word_ult; prove
     (`!v:byte. val(word_zx v:int32) = val v`, SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH])]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
    MLDSA_SIGNING_BRANCH_TAC in
  let run row over =
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES;C_ARGUMENTS;
      C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN (vsubst[mk_small_numeral row,`row:num`]
      (at `mld_unpack_hints_ret omega rows b row = word 4294967295`)) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_HINT_COUNT_ERROR THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mld_hints_start]) THEN RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    (if row=0 && not over then ASM_MESON_TAC[CONJUNCT1 LT] else
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r)
      [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    let snap k = FIRST_ASSUM(fun th ->
      let r = SPEC (mk_small_numeral k) th in
      if can (find_term (fun v -> is_const v && name_of v = "bytes8")) (concl r) then
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV r) else failwith "hint count") in
    MAP_EVERY snap (if row=0 then [0] else [row-1;row]) THEN
    steps 1 dispatch THEN
    let j = dispatch + (if row=0 then 2 else 3) in
    steps (dispatch+1) (j-1) THEN
    steps j (j+2) THEN branch THEN
    (if over then ALL_TAC else steps (j+3) (j+3) THEN branch) THEN
    let k = if over then j+3 else j+4 in
    steps k (k+9) THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]) in
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THENL map (fun row ->
    MAP_EVERY X_GEN_TAC [`sig:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 32 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`over:bool`] THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN
    STRIP_TAC THEN BOOL_CASES_TAC `over:bool` THENL [run row true;run row false]) (0--(rows-1)));;

let MLDSA_SIG_UNPACK_HINTS_65_COUNT_REJECT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_count_reject MLDSA_HINT_COUNT65_EXEC 6 55 3248
    (layout "mldsa65_sig_unpack_hints") 0xc420);;

let MLDSA_SIG_UNPACK_HINTS_87_COUNT_REJECT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_count_reject MLDSA_HINT_COUNT87_EXEC 8 75 4544
    (layout "mldsa87_sig_unpack_hints") 0x1085c);;
