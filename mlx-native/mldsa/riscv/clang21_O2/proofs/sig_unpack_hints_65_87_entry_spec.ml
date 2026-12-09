(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_count_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Reuse the image byte lists defined by the count-rejection proofs. *)
let mldsa_sig_unpack_hints_clear rows omega hint_base s5off
    entry finish row_branch after_memset mc =
  let n = mk_small_numeral in
  let at = vsubst [n rows,`rows:num`; n omega,`omega:num`;
                   n hint_base,`base:num`; n (omega+rows),`hintlen:num`;
                   n s5off,`s5off:num`; n entry,`entry:num`;
                   n after_memset,`after_memset:num`] in
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    (find ((=) mc o lhand o concl) (definitions())) (entry,finish) in
  let dispatch = (row_branch-entry)/4+1 in
  prove
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !row. row<rows ==> !sig h pc sp ra.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mf /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [h,1024;word_sub sp (word 32),32] /\
    ALLPAIRS nonoverlapping [h,1024;word_sub sp (word 32),32]
       [word pc,libmldsa_size;word_add sig (word base),hintlen;ea,el]
    ==> ?delta. !e b mc mr saved0 saved1 saved2 saved3 saved4 saved5.
    mld_hints_start omega b row <= val(b(omega+row)) /\ val(b(omega+row))<=omega
    ==> ensures riscv
      (\s. ALL (\(p,d). bytes_loaded s p d)
                 (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = sp /\
           C_ARGUMENTS [h;sig;word row] s /\
           read S0 s = saved0 /\ read S1 s = saved1 /\ read S2 s = saved2 /\
           read S3 s = saved3 /\ read S4 s = saved4 /\ read S5 s = saved5 /\
           (!j. j<hintlen ==> read(memory :> bytes8(word_add sig (word(base+j)))) s = b j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+after_memset) /\ read SP s = word_sub sp (word 32) /\
           read S0 s = sig /\ read S1 s = word row /\ read S2 s = h /\
           read S3 s = word_zx (b(omega+row)) /\ read S4 s = word(mld_hints_start omega b row) /\
           read S5 s = word_add sig (word s5off) /\
           read(memory :> bytes32(word_sub sp (word 4))) s = ra /\
           read(memory :> bytes32(word_sub sp (word 8))) s = saved0 /\
           read(memory :> bytes32(word_sub sp (word 12))) s = saved1 /\
           read(memory :> bytes32(word_sub sp (word 16))) s = saved2 /\
           read(memory :> bytes32(word_sub sp (word 20))) s = saved3 /\
           read(memory :> bytes32(word_sub sp (word 24))) s = saved4 /\
           read(memory :> bytes32(word_sub sp (word 28))) s = saved5 /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [h,1024;word_sub sp (word 32),32;word_add sig (word base),hintlen;ea,el;word(pc + got_memset),4]
             [h,1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5] ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(word_sub sp (word 32),32)])`,
  let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
  let zx = prove (`!b:byte. word_zx b:int32 = word(val b)`, REWRITE_TAC[word_zx]) in
  let zero_word = prove
   (`!s:riscvstate h i. read(memory :> bytes(h,1024)) s = 0 /\ i<256
      ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[VAL_WORD_0;BYTES32_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;
      DIMINDEX_32;ARITH_RULE `32 DIV 8=4`] THEN
    MP_TAC(AP_TERM `\n:num. (n DIV 2 EXP (8*(4*i))) MOD 2 EXP (8*4)`
      (ASSUME `read(memory :> bytes(h,1024)) (s:riscvstate)=0`)) THEN
    BETA_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD;DIV_0;MOD_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `i<256 ==> MIN (1024-4*i) 4=4`]) in
  let run row =
    MAP_EVERY X_GEN_TAC [`sig:int32`;`h:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 32 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    let offsets = map (fun n -> WORD_RULE(vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral (32-n),`k:num`]
      `word_sub (word_add sp (word 32)) (word n):int32 = word_add sp (word k)`))
      [4;8;12;16;20;24;28;32] in
    REWRITE_TAC(ALL::PAIRWISE::ALLPAIRS::NONOVERLAPPING_CLAUSES::WORD_ADD_0::offsets) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
      MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `memset_events:num->int32->int32->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "memset")) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;
      MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_hints_start] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    let snap j = FIRST_ASSUM(fun th ->
      let r = SPEC (mk_small_numeral j) th in
      if can (find_term (fun v -> is_const v && name_of v = "bytes8")) (concl r) then
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV r) else failwith "hint count") in
    MAP_EVERY snap (if row=0 then [omega] else [omega+row-1;omega+row]) THEN
    steps 1 dispatch THEN
    let j = dispatch + (if row=0 then 2 else 3) in
    steps (dispatch+1) (j-1) THEN
    let branch = RULE_ASSUM_TAC(REWRITE_RULE[word_ult;relational2;
        prove (`!v:byte. val(word_zx v:int32) = val v`, SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH])]) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN MLDSA_SIGNING_BRANCH_TAC in
    steps j (j+2) THEN branch THEN steps (j+3) (j+3) THEN branch THEN steps (j+4) (j+4) THEN
    steps (j+5) (j+7) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` (j+8) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS
      (mk_var("s" ^ string_of_int(j+8),`:riscvstate`)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "memset"
      [`read events s`;`pc:num`;`h:int32`;`word 0:int32`;`word 1024:int32`;at `word(pc+after_memset):int32`] (j+9) THEN
    let sn = mk_var("s" ^ string_of_int(j+9),`:riscvstate`) in
    SUBGOAL_THEN (vsubst[sn,`s:riscvstate`] `read(memory :> bytes(h,1024)) s = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[WORD_ZX_0];ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[zx;APPEND;GSYM APPEND_ASSOC;zero_word] THEN
    REPEAT CONJ_TAC THEN
    (TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
     TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC)) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REPEAT CONJ_TAC THENL map run (0--(rows-1)));;

let MLDSA_SIG_UNPACK_HINTS_65_CLEAR  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_clear 6 55 3248 2047 (layout "mldsa65_sig_unpack_hints") 0xc51c
    0xc420 0xc454
    `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`);;

let MLDSA_SIG_UNPACK_HINTS_87_CLEAR  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_clear 8 75 4544 4096 (layout "mldsa87_sig_unpack_hints") 0x10960
    0x1085c 0x10890
    `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`);;
