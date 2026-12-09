(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_rejection_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_x4_initial_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_4X_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let a=`a:num->int32` and m=`M:num->num` and seed=`seed:int32` and pc=`pc:num` and nums=0--3 in
  let prefix=`!mf ea el ev. memset_full_contract mf ea el ev ==> T` in
  let qs,body=strip_forall prefix in
  let stmt=`!a seed M pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
    (!j. j<4 ==> aligned 4 (a j) /\ mld_rej_uniform_terminates (mld_shake128_stream 34 (M j))) /\
    PAIRWISE nonoverlapping [word_sub stackpointer (word 4736),4736;a 0,1024;a 1,1024;a 2,1024;a 3,1024] /\
    nonoverlapping (word_sub stackpointer (word 4736),4736) (seed,226) /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word 4736),4736;a 0,1024;a 1,1024;a 2,1024;a 3,1024]
       [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e mc mr. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
          read PC s=word(pc + mldsa_poly_uniform_4x) /\ read RA s=ra /\ read SP s=stackpointer /\ C_ARGUMENTS [a 0;a 1;a 2;a 3;seed] s /\
          (!j. j<4 ==> read(memory :> bytes(word_add seed (word(64*j)),34)) s=M j) /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=ra /\ (!j. j<4 ==> read(memory :> bytes(a j,1024)) s=num_of_wordlist(list_of_seq(mld_poly_uniform (M j)) 256)) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta
           [seed,226;word_sub stackpointer (word 4736),4736;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
           [word_sub stackpointer (word 4736),4736;a 0,1024;a 1,1024;a 2,1024;a 3,1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4736),4736);
        memory :> bytes(a 0,1024);memory :> bytes(a 1,1024);memory :> bytes(a 2,1024);memory :> bytes(a 3,1024)])` in
  let stmt=list_mk_forall(qs,mk_imp(fst(dest_imp body),stmt)) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open poly_uniform_4x" in
  let exec=MLDSA_SIGNING_EXEC "mldsa_poly_uniform_4x" (layout_range "mldsa_poly_uniform_4x") and
      init=MLDSA_SIGNING_EXEC "mldsa_uniform_shake128x4_init_ret"
        (layout_range "mldsa_shake128x4_init") in
  let addr n=vsubst[mk_small_numeral n,`n:num`] `word_add base (word n):int32` in

  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let witness name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let sub a b=WORD_RULE(vsubst[addr a,`a:int32`;mk_small_numeral b,`b:num`;addr(a-b),`r:int32`]
    `word_sub a (word b):int32=r`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;WORD_ADD_0;MULT_CLAUSES] in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm n=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE(ar@[sub n 336;sub n 16]) o CONV_RULE flat o
    REWRITE_RULE[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE;mldsa_rv32_uniform_state;
      mldsa_rv32_uniform_blocks;CONJUNCT1 keccak_squeeze;ADD_CLAUSES] in
  let prep n label th=MP_TAC(norm n th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
   DISCH_THEN(witness label) in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let big n name xs j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(j-1)) THEN
    REMOVE_THEN name (MP_TAC o norm n o SPECL xs) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let apply n =
    SUBGOAL_THEN(mk_comb(`aligned 16:int32->bool`,addr n)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    USE_THEN "initial" (prep n "first" o SPECL[addr n;seed;pc]) THEN
    prep n "reject" (SPECL[addr n;pc;a;m] MLDSA_UNIFORM_4X_REJECTION) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports (map(fun j->parse_term("S"^string_of_int j)) (0--11)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--28) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake128x4_init):int32` 29 THEN
    RV32_JALR_STEP_TAC init `word(pc+0x742c):int32` 30 THEN
    big n "first" [`read events s30`;m;`val(mc:int32)`;`val(mr:int32)`] 31 THEN
    big n "reject" ([`read events s31`]@imports) 32 THEN
    RV32_IMAGE_STEPS_TAC exec [33;34] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake128x4_release):int32` 35 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(ar@[sub n 16]) exec "release"
     [`read events s`;addr(n+64);pc;`mc:int32`;`mr:int32`;addr n;`read RA s`] 36 THEN
    RV32_IMAGE_STEPS_TAC exec (37--42) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 43 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st 43) THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;pc;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] 44 THEN
    RV32_IMAGE_STEPS_TAC exec (45--60) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
    LABEL_TAC "initial" (MATCH_MP(SPEC_ALL MLDSA_UNIFORM_4X_INITIAL_SHAKE) ext) THEN
    witness "release" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_SHAKE128X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext) THEN
    witness "fill" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext)) THEN
    MAP_EVERY X_GEN_TAC [a;seed;m;pc] THEN WORD_FORALL_OFFSET_TAC 4736 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;
      WORD_RULE `word_sub (word_add base (word 4736)) (word 4736):int32=base`] THEN CONV_TAC flat THEN REWRITE_TAC ar THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(mk_var("p"^string_of_int j,`:int32`),mk_comb(a,mk_small_numeral j)))) nums THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC (MATCH_MP(SPEC `base:int32` MLDSA_UNIFORM_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`)) THENL
      [apply 352;apply 336]));;
