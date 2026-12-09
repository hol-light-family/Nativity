(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rounds_spec.ml";;

(* From the return of the initial SHAKE squeeze to the release call.
   M holds the four 66-byte extended seeds. Only D can affect the trace. *)
let mldsa_rv32_eta_rejection level eta entry finish initial dispatch loop =
  let num=mk_small_numeral and js=0--3 and sp=`sp:int32` and pc=`pc:num` and a=`a:num->int32` and d=`D:num->bool list` in
  let short=eta=2 in let n=if short then 1 else 2 and stride=if short then 160 else 288 in
  let total=336+1216+3*stride+136*n in
  let live=if short then `read S4 s=a 0 /\ read S3 s=a 1 /\ read S2 s=(a:num->int32) 2` else
    `read S3 s=a 0 /\ read S2 s=a 1 /\ read(memory :> bytes32(word_add sp (word 16))) s=(a:num->int32) 2` in
  let bind=vsubst[num eta,`eta:num`;num n,`n:num`;num stride,`stride:num`;num total,`total:num`;num(136*n),`len:num`;
    num entry,`entry:num`;num finish,`finish:num`;mk_abs(`s:riscvstate`,live),`live:riscvstate->bool`] in
  let stmt=list_mk_forall([sp;pc;a;d],bind
   `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ (!j. j<4 ==> aligned 4 (a j)) /\
    PAIRWISE nonoverlapping [a 0,1024;a 1,1024;a 2,1024;a 3,1024] /\
    ALLPAIRS nonoverlapping (CONS (word_sub sp (word 336),total) [a 0,1024;a 1,1024;a 2,1024;a 3,1024]) [word pc,libmldsa_size] /\
    ALL (nonoverlapping (word_sub sp (word 336),total)) [a 0,1024;a 1,1024;a 2,1024;a 3,1024] ==>
    ?delta. !M e cp ms rb. (!j. j<4 ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (M j)) /\
                                          mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (M j))=D j) ==>
    ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=word_add sp (word 1216) /\ live s /\
          read(memory :> bytes32(word_add sp (word 20))) s=a 3 /\
          (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(32+200*j)))) s=mldsa_rv32_eta_state (M j) n) /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+stride*j)),len)) s=mldsa_rv32_eta_block (M j) 0 n) /\ read events s=e)
     (\s. read PC s=word(pc+finish) /\
          (!j. j<4 ==> read(memory :> bytes(a j,1024)) s=num_of_wordlist(list_of_seq(mld_rej_eta_poly eta (mld_shake256_stream 66 (M j))) 256)) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 336),total;word(pc + rodata_mld_KeccakF_RoundConstants),192]
            [word_sub sp (word 336),total;a 0,1024;a 1,1024;a 2,1024;a 3,1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 336),total);memory :> bytes(a 0,1024);memory :> bytes(a 1,1024);
                 memory :> bytes(a 2,1024);memory :> bytes(a 3,1024)])`) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta rejection" in
  let m=`M:num->num` and get f j=mk_comb(f,num j) and var name ty j=mk_var(name^string_of_int j,ty) in
  let p=var "p" `:int32` and c=var "c" `:num` and b=var "buf" `:num` and dec=var "bits" `:bool list` and old=var "old" `:int32 list` in
  let counts t j=list_mk_icomb "mldsa_rv32_eta_prefix_count" [get d j;t] and pref t j=list_mk_icomb "mldsa_rv32_eta_prefix" [num eta;get m j;t] in
  let bits=bind `\j:num. mldsa_rv32_eta_block_bits (D j) 0 n` and bufs=bind `\j:num. mldsa_rv32_eta_block (M j) 0 n` in
  let at f j=rhs(concl(BETA_CONV(get f j))) in
  let top=`word_add base (word 336):int32` and ar=[WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32=base`;
    GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES] in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE ar o CONV_RULE flat o
    REWRITE_RULE[mldsa_rv32_eta_loopstate;mldsa_rv32_eta_frame;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_rejection_"^string_of_int level)(entry,finish) in
  let prepare lab th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN(mk_var(lab,`:(32 address_uarch_event)list`))(LABEL_TAC lab)) in
  let big lab xs n=REMOVE_THEN lab (MP_TAC o norm o SPECL xs) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let count0=prove(`mldsa_rv32_eta_prefix_count D 0=0`,REWRITE_TAC[mldsa_rv32_eta_prefix_count;mldsa_rv32_eta_count;
    MULT_CLAUSES;SUB_LIST_CLAUSES;FILTER;LENGTH] THEN ARITH_TAC) in
  let pref0=prove(`mldsa_rv32_eta_prefix eta M 0=[]`,REWRITE_TAC[mldsa_rv32_eta_prefix;mldsa_rv32_eta_words;
    MULT_CLAUSES;mld_rej_eta_list;list_of_seq;FILTER;MAP;SUB_LIST_CLAUSES]) in
  let model j=norm(REWRITE_RULE[count0;pref0;APPEND](SPECL[num eta;get m j;get d j;`0`;num n]MLDSA_ETA_BLOCK_MODEL)) in
  let guard=list_mk_disj(map(fun j->mk_binop `(<):num->num->bool` (c j) `256`)js) in
  let allcounts t=MP_TAC(SPECL[num eta;m;d;t] MLDSA_ETA_ACTIVE_ROUNDS) THEN CONV_TAC flat THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[mldsa_rv32_eta_active;MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN CONV_TAC flat THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] in
  let finish_counts t=MAP_EVERY(fun j->MP_TAC(SPECL[get d j;t]MLDSA_ETA_PREFIX_BOUND) THEN
    ASM_REWRITE_TAC[] THEN TRY DISCH_TAC)js THEN
    allcounts t THEN REWRITE_TAC[LT_REFL] THEN TRY DISCH_TAC THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(mk_eq((if t=num n then c j else counts t j),`256`)) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      MP_TAC(SPECL[num eta;get m j;get d j;t] MLDSA_ETA_PREFIX_DONE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)js in
  let decide active=
    (if active then prepare "loop" (SPECL[top;pc;a;d;num n]loop) else ALL_TAC) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(b j,at bufs j)) THEN ABBREV_TAC(mk_eq(dec j,at bits j)) THEN
      ABBREV_TAC(mk_eq(old j,pref(num n)j)) THEN MP_TAC(model j) THEN ASM_REWRITE_TAC[APPEND] THEN STRIP_TAC THEN
      MP_TAC(SPECL[num eta;get m j;get d j;num n] MLDSA_ETA_PREFIX_COUNT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)js THEN
    SUBGOAL_THEN(if active then guard else mk_neg guard) ASSUME_TAC THENL [allcounts(num n) THEN MESON_TAC[];ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;pc;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    big "initial" [bufs;`read events s0`] 1 THEN big "dispatch" [`read events s1`] 2 THEN
    (if active then RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
      big "loop" [m;`read events s2`;`cp:num`;`ms:num`;`rb:num`] 3 else ALL_TAC) THEN
    finish_counts (if active then `mldsa_rv32_eta_rounds D` else num n) THEN
    W(fun(asl,_)->let rewrites=filter(fun th->is_eq(concl th) && (name_of(fst(strip_comb(rhs(concl th))))="list_of_seq" ||
      rhs(concl th)=`256`))(map snd asl) in RULE_ASSUM_TAC(REWRITE_RULE(rewrites@[LENGTH_LIST_OF_SEQ;ARITH_RULE `4*256=1024`]))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;
    NONOVERLAPPING_CLAUSES;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC flat THEN REWRITE_TAC ar THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN MAP_EVERY(fun j->ABBREV_TAC(mk_eq(p j,get a j)) THEN ABBREV_TAC(mk_eq(c j,counts(num n)j)))js THEN STRIP_TAC THEN
    MAP_EVERY(fun j->MP_TAC(SPECL[get d j;num n] MLDSA_ETA_PREFIX_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)js THEN
    SUBGOAL_THEN `aligned 4 (word pc:int32) /\ aligned 4 (word_add base (word 336):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    prepare "initial" (SPECL[pc;top;a;bits]initial) THEN prepare "dispatch" (SPECL(pc::top::p 0::p 1::map c js)dispatch) THEN
    ASM_CASES_TAC(bind `n<mldsa_rv32_eta_rounds D`) THENL [decide true;decide false]);;
