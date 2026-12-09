(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_entry_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_scan_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_padding_spec.ml";;

let mldsa_hint_full_at rows omega base entry =
  let n = mk_small_numeral in
  vsubst [n rows,`rows:num`; n (rows-1),`last_row:num`; n omega,`omega:num`;
          n base,`hintbase:num`; n (base+omega),`countoff:num`;
          n (omega+rows),`hintlen:num`; n entry,`entry:num`];;

let mldsa_hint_full_at_65 = mldsa_hint_full_at 6 55 3248 (layout "mldsa65_sig_unpack_hints");;

let mldsa_hint_full_at_87 = mldsa_hint_full_at 8 75 4544 (layout "mldsa87_sig_unpack_hints");;

let mldsa_sig_unpack_hints_full_stmt at =
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !h sig pc sp ra row (b:num->byte).
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 h /\
    aligned 4 mf /\ aligned 4 ra /\ row<rows /\
    PAIRWISE nonoverlapping [h,1024;word_sub sp (word 32),32] /\
    ALLPAIRS nonoverlapping [h,1024;word_sub sp (word 32),32]
       [word pc,libmldsa_size;word_add sig (word hintbase),hintlen;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(p,d). bytes_loaded s p d)
                 (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = sp /\
           C_ARGUMENTS [h;sig;word row] s /\
           (!j. j<hintlen ==> read(memory :> bytes8(word_add sig (word(hintbase+j)))) s = b j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s = mld_unpack_hints_ret omega rows b row /\
           (C_RETURN s = word 0 ==> !i. i<256 ==>
             read(memory :> bytes32(word_add h (word(4*i)))) s = mld_unpack_hints omega b row i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [h,1024;word_sub sp (word 32),32;word_add sig (word hintbase),hintlen;ea,el;word(pc + got_memset),4]
             [h,1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(word_sub sp (word 32),32)])`);;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_sig_unpack_hints_full_stmt mldsa_hint_full_at_65;;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_sig_unpack_hints_full_stmt mldsa_hint_full_at_87;;

let MLDSA_SIG_UNPACK_HINTS_FULL_TAC at exec count_reject clear_th index_result padding_result =
  let lo = (at `mld_hints_start omega (b:num->byte) row`)
  and stop = (at `val((b:num->byte)(omega+row))`) in
  let ordered = vsubst[lo,`lo:num`;stop,`stop:num`]
    `!j. lo<j /\ j<stop ==> val((b:num->byte)(j-1))<val(b j)` in
  let fit = ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC in
  let choose name th =
    MP_TAC th THEN ANTS_TAC THENL [fit;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name)) in
  let fst_args = [`sig:int32`;`h:int32`;`pc:num`] in
  let apply name args n =
    REMOVE_THEN name (MP_TAC o SPECL args) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  let indices =
    SUBGOAL_THEN (at `!i. i<omega ==> read(memory :> bytes8(word_add sig (word(hintbase+i)))) s0 = (b:num->byte) i`)
      ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE (at `(i:num)<omega ==> i<hintlen`)];ALL_TAC] THEN
    SUBGOAL_THEN (at `!i. i<omega ==> read(memory :> bytes8(word_add (word_add sig (word hintbase)) (word i))) s0 =
                             (b:num->byte) i`)
      ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD];ALL_TAC] in
  let restore_slots = map (fun n -> WORD_RULE(vsubst
    [mk_small_numeral n,`n:num`;mk_small_numeral (32-n),`k:num`]
    `word_sub sp (word n):int32 = word_add (word_sub sp (word 32)) (word k)`))
    [4;8;12;16;20;24;28] in
  let output status =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;GSYM WORD_ADD;GSYM WORD_ADD_ASSOC;status;
      WORD_RULE `word_add (word_sub sp (word 32)) (word 32):int32 = sp`] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    TRY(DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[mld_unpack_hints] THEN NO_TAC) THEN
    TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[mld_unpack_hints] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) in
  let code_loaded =
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS in
  let good_counts = mk_conj
    (mk_binop `(<=):num->num->bool` lo stop,mk_binop `(<=):num->num->bool` stop (at `omega:num`)) in
  let bad_counts = mk_disj
    (mk_binop `(<):num->num->bool` (at `omega:num`) stop,mk_binop `(<):num->num->bool` stop lo) in
  let reject =
   SUBGOAL_THEN bad_counts ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    let reject = (at `mld_unpack_hints_ret omega rows (b:num->byte) row = word 4294967295`) in
    SUBGOAL_THEN reject ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_HINT_COUNT_ERROR THEN ASM_REWRITE_TAC[] THEN NO_TAC;ALL_TAC] THEN
    let over = mk_binop `(<):num->num->bool` (at `omega:num`) stop in
    let spec = UNDISCH(SPEC `row:num` count_reject) in
    choose "reject" (SPECL [`sig:int32`;`pc:num`;`sp:int32`;`ra:int32`;over] spec) THEN
    EXISTS_TAC `reject:(32 address_uarch_event)list` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN code_loaded THEN
    SUBGOAL_THEN (at `!i. i<rows ==> read(memory :> bytes8(word_add sig (word(countoff+i)))) s0 = (b:num->byte)(omega+i)`)
      ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE (at `(countoff:num)+i=hintbase+(omega+i)`)] THEN ASM_SIMP_TAC[ARITH_RULE (at `(i:num)<rows ==> omega+i<hintlen`)];ALL_TAC] THEN
    REMOVE_THEN "reject" (MP_TAC o SPECL [`e:(32 address_uarch_event)list`;`h:int32`;`b:num->byte`;
      `mc:num`;`val(mf:int32)`;`mr:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    output (ASSUME reject) in
  let accept =
  let clear = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
    clear_th) (ASSUME `memset_full_contract mf ea el ev`) in
  choose "clear" (SPECL (fst_args @ [`sp:int32`;`ra:int32`])
    (UNDISCH(SPEC `row:num` clear))) THEN
  choose "scan" (SPECL (fst_args @ [lo;stop;`b:num->byte`]) index_result) THEN
  choose "padding" (SPECL [`sig:int32`;`pc:num`;`row:num`;stop;`b:num->byte`]
    padding_result) THEN
  ASM_CASES_TAC ordered THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
  ENSURES_INIT_TAC "s0" THEN indices THEN
  code_loaded THEN
  apply "clear" ([`e:(32 address_uarch_event)list`;`b:num->byte`;`mc:num`;`mr:num`] @
    map (fun r -> list_mk_icomb "read" [r;`s0:riscvstate`]) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`]) 1 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[word_zx]) THEN apply "scan" [`read events s1`] 2 THEN
  SUBGOAL_THEN
    (at `mld_unpack_hints_ret omega rows (b:num->byte) row =
       (if (!j. mld_hints_start omega b row<j /\ j<val(b(omega+row)) ==> val(b(j-1))<val(b j))
        then if (row:num)=last_row /\ ~(!j. val(b(omega+row))<=j /\ j<omega ==> b j=word 0)
             then word 4294967295 else word 0
        else word 4294967295)`) (LABEL_TAC "model_status") THENL
   [REWRITE_TAC[mld_unpack_hints_ret;mld_unpack_hints_ok;ARITH_RULE (at `(rows:num)-1=last_row`)] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* PADDING_RESULT reaches the first restore. A rejected index reaches
     the preceding instruction which sets A0 to -1. Both exits reload
     RA and S0-S5, release the 32-byte frame, and return. *)
  W(fun (asl,_) ->
    let load = RULE_ASSUM_TAC(REWRITE_RULE restore_slots) in
    if exists(fun (_,th) -> concl th = ordered) asl then
      apply "padding" [`read events s2`] 3 THEN load THEN RV32_IMAGE_STEPS_TAC exec (4--12)
    else load THEN RV32_IMAGE_STEPS_TAC exec (3--12)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RISCV_JALR_ALIGNED_MASK_WORD]) THEN
  REMOVE_THEN "model_status" (fun ret -> output ret)) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC good_counts THENL
   [UNDISCH_TAC good_counts THEN STRIP_TAC THEN accept;
    reject];;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_SIG_UNPACK_HINTS_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_SIG_UNPACK_HINTS_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
