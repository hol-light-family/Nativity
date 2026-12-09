(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_loop_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_initial_passes_spec.ml";;

(* From the return of the first five-block squeeze to the cleanup call.
   These four 34-byte public seeds determine every rejection and refill. *)
let MLDSA_UNIFORM_4X_REJECTION  = assuming_proofs (fun () ->
  let sp=`sp:int32` and pc=`pc:num` and a=`a:num->int32` and m=`M:num->num` in
  let lo=fst(dest_imp(concl(SPECL[sp;pc;a;m;`0`] MLDSA_UNIFORM_4X_REFILL_ITERATION))) in
  let stmt=list_mk_forall([sp;pc;a;m],vsubst[lo,`layout:bool`]
   `layout /\ (!j. j<4 ==> mld_rej_uniform_terminates(mld_shake128_stream 34 (M j))) ==>
    ?delta. !e cp ms rb. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+0x7474) /\ read SP s=sp /\ read S3 s=a 0 /\ read S1 s=word_add sp (word 864) /\
          read(memory :> bytes32(word_add sp (word 44))) s=a 1 /\ read(memory :> bytes32(word_add sp (word 48))) s=a 2 /\
          read(memory :> bytes32(word_add sp (word 52))) s=a 3 /\
          read(memory :> bytes32(word_add sp (word 56))) s=word_add sp (word 3456) /\
          (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(64+200*j)))) s=mldsa_rv32_uniform_state (M j) 0) /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(864+864*j)),840)) s=mldsa_rv32_uniform_blocks (M j) 0 5) /\
          read events s=e)
     (\s. read PC s=word(pc+0x7830) /\
          (!j. j<4 ==> read(memory :> bytes(a j,1024)) s=num_of_wordlist(list_of_seq(mld_poly_uniform (M j)) 256)) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 336),4632;word(pc + rodata_mld_KeccakF_RoundConstants),192]
             [word_sub sp (word 336),4632;a 0,1024;a 1,1024;a 2,1024;a 3,1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 336),4632);memory :> bytes(a 0,1024);memory :> bytes(a 1,1024);
                 memory :> bytes(a 2,1024);memory :> bytes(a 3,1024)])`) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open uniform rejection" in
  let nums=0--3 and num=mk_small_numeral and top=`word_add base (word 336):int32` in
  let p j=mk_var("p"^string_of_int j,`:int32`) and old j=mk_var("old"^string_of_int j,`:int32 list`) in
  let arg f j=mk_comb(f,num j) in
  let words j=vsubst[arg m j,`x:num`] `mldsa_rv32_uniform_words x 0` in
  let len j=mk_icomb(`LENGTH:int32 list->num`,old j) in
  let bs=`\j:num. mldsa_rv32_uniform_blocks (M j) 0 5` in
  let ar=[WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32=base`;
          GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES] in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE ar o CONV_RULE flat o
    REWRITE_RULE[mldsa_rv32_uniform_loopstate;mldsa_rv32_uniform_frame;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let test=list_mk_disj(map(fun j->mk_binop `(<):num->num->bool` (len j) `256`) nums) in
  let exec=MLDSA_SIGNING_EXEC "mldsa_uniform_rejection" (0x7474,0x7830) in
  let prepare label th = MP_TAC(norm th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label)) in
  let big label xs n=REMOVE_THEN label (MP_TAC o norm o SPECL xs) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let active=`mldsa_rv32_uniform_active M 0` in
  let setactive=
    SUBGOAL_THEN(mk_eq(active,test)) ASSUME_TAC THENL
     [REWRITE_TAC[mldsa_rv32_uniform_active;MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN
      CONV_TAC flat THEN ASM_REWRITE_TAC[DE_MORGAN_THM];ALL_TAC] in
  let decide do_loop =
    (if do_loop then prepare "loop" (SPECL[top;pc;a;m] MLDSA_UNIFORM_4X_REFILL_LOOP) else
      SUBGOAL_THEN `mldsa_rv32_uniform_rounds M=0` (LABEL_TAC "finished") THENL
       [MP_TAC(SPECL[m;`0`] MLDSA_UNIFORM_ACTIVE_ROUNDS) THEN CONV_TAC flat THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;ALL_TAC]) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;pc;`cp:num`;`ms:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    big "initial" [`read events s0`] 1 THEN big "dispatch" [`read events s1`] 2 THEN
    (if do_loop then RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
      big "loop" [`read events s2`;`cp:num`;`ms:num`;`rb:num`] 3 else ALL_TAC) THEN
    MAP_EVERY(fun j -> MP_TAC(SPECL[m;num j] MLDSA_UNIFORM_ROUNDS_RESULT) THEN CONV_TAC flat THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)nums THEN
    W(fun(asl,_)->let polys=filter (fun th->is_eq(concl th) && name_of(fst(strip_comb(rhs(concl th))))="list_of_seq")
      (map snd asl) in RULE_ASSUM_TAC(REWRITE_RULE(polys@[LENGTH_LIST_OF_SEQ;ARITH_RULE `4*256=1024`]))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC flat THEN REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(p j,arg a j)) THEN ABBREV_TAC(mk_eq(old j,words j))) nums THEN STRIP_TAC THEN
    MAP_EVERY(fun j -> MP_TAC(SPECL[arg m j;`0`] MLDSA_UNIFORM_WORDS_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF](SPEC(arg m j) MLDSA_UNIFORM_INITIAL_MODEL)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC)nums THEN
    SUBGOAL_THEN `aligned 4 (word pc:int32) /\ aligned 4 (word_add base (word 336):int32)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    prepare "initial" (SPECL[pc;top;a;bs] MLDSA_UNIFORM_4X_INITIAL_PASSES) THEN
    prepare "dispatch" (SPECL(pc::top::p 0::map len nums) MLDSA_UNIFORM_4X_INITIAL_DISPATCH) THEN
    setactive THEN ASM_CASES_TAC test THENL [decide true;decide false]));;
