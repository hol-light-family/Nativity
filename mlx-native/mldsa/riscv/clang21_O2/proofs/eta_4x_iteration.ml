(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_loopstate.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_stream_spec.ml";;

let mldsa_rv32_eta_iteration level eta entry finish shake pass test =
  let js=0--3 and num=mk_small_numeral and short=eta=2 in
  let sp=`sp:int32` and pc=`pc:num` and a=`a:num->int32` and ds=`D:num->bool list` and k=`k:num` in
  let m=`M:num->num` and get f j=mk_comb(f,num j) in
  let prefix t j=list_mk_icomb "mldsa_rv32_eta_prefix" [num eta;get m j;t] in
  let count t j=list_mk_icomb "mldsa_rv32_eta_prefix_count" [get ds j;t] in
  let var n ty j=mk_var(n^string_of_int j,ty) in let p=var "p" `:int32` and c=var "c" `:num` and next=var "n" `:num` in
  let old=var "old" `:int32 list` and out=var "new" `:int32 list` and b=var "buf" `:num` and d=var "bits" `:bool list` in
  let bind=vsubst[num eta,`eta:num`;num entry,`entry:num`;num finish,`finish:num`;
    num(if short then 2168 else 2552),`total:num`;num(if short then 1808 else 2192),`upper:num`] in
  let rr=bind `[word_sub sp (word 336):int32,total;word(pc + rodata_mld_KeccakF_RoundConstants),192]` and
      wr=bind `[word_sub sp (word 336):int32,336;word_add sp (word 24),upper;(a:num->int32) 0,1024;a 1,1024;a 2,1024;a 3,1024]` in
  let stmt=bind(vsubst[rr,`rr:(int32#num)list`;wr,`wr:(int32#num)list`]
    `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ (!j. j<4 ==> aligned 4 (a j)) /\
     PAIRWISE nonoverlapping [a 0,1024;a 1,1024;a 2,1024;a 3,1024] /\
     ALLPAIRS nonoverlapping (CONS (word_sub sp (word 336),total) [a 0,1024;a 1,1024;a 2,1024;a 3,1024]) [word pc,libmldsa_size] /\
     ALL (nonoverlapping (word_sub sp (word 336),total)) [a 0,1024;a 1,1024;a 2,1024;a 3,1024] ==>
     ?delta. !M e cp ms rb. (!j. j<4 ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (M j)) /\
       mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (M j))=D j) ==>
     ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=word(pc+entry) /\ mldsa_rv32_eta_loopstate eta sp a D M k s /\ read events s=e)
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=(if mldsa_rv32_eta_active D (k+1) then word(pc+entry) else word(pc+finish)) /\
           mldsa_rv32_eta_loopstate eta sp a D M (k+1) s /\ read events s=APPEND delta e /\ memaccess_inbounds delta rr wr)
      (mldsa_rv32_eta_frame eta sp a)`) in
  let stmt=list_mk_forall([sp;pc;a;ds;k],stmt) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta iteration" in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_iteration_"^string_of_int level) (entry,finish) in
  let top=`word_add base (word 336):int32` and stack=WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32=base` in
  let ar=[stack;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE ar o CONV_RULE flat o
    REWRITE_RULE[LET_DEF;LET_END_DEF;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let prepare lab th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN(mk_var(lab,`:(32 address_uarch_event)list`))(LABEL_TAC lab)) in
  let big lab xs n=REMOVE_THEN lab (MP_TAC o norm o SPECL xs) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let cs=`\j:num. mldsa_rv32_eta_prefix_count (D j) k` and bits=`\j:num. mldsa_rv32_eta_block_bits (D j) k 1` and
      bufs=`\j:num. mldsa_rv32_eta_block (M j) k 1` and states=`\j:num. mldsa_rv32_eta_state (M j) k` in
  let at f j=rhs(concl(BETA_CONV(get f j))) in
  let state=prove(`keccak_squeeze 1 (mldsa_rv32_eta_state v k)=mldsa_rv32_eta_state v (k+1)`,
    REWRITE_TAC[mldsa_rv32_eta_state;MLD_KECCAK_SQUEEZE_ADD;ADD_SYM]) in
  let specialize j=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL[num eta;get m j;get ds j;k;`1`] MLDSA_ETA_BLOCK_MODEL)) in
  let flag j=vsubst[c j,`c:num`] `word(bitval(c<256)):int32` in
  let pair j t=vsubst[p j,`p:int32`;p t,`q:int32`;c j,`u:num`;c t,`v:num`]
    `nonoverlapping (p,4*u) (word_add q (word(4*v)):int32,4*(256-v))` in
  let slot j=vsubst[p j,`p:int32`;next j,`n:num`;out j,`l:int32 list`]
    `read(memory :> bytes(p,4*n)) (s2:riscvstate)=num_of_wordlist(l:int32 list)` in
  prove(stmt,WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mldsa_rv32_eta_loopstate;mldsa_rv32_eta_frame;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;
                ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN CONV_TAC flat THEN REWRITE_TAC ar THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(p j,get a j)) THEN ABBREV_TAC(mk_eq(c j,count k j)) THEN
      ABBREV_TAC(mk_eq(next j,count `k+1` j)))js THEN STRIP_TAC THEN
    MAP_EVERY(fun j->MP_TAC(SPECL[get ds j;k] MLDSA_ETA_PREFIX_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL[get ds j;`k+1`] MLDSA_ETA_PREFIX_BOUND) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN(vsubst[c j,`u:num`] `4*u<=1024 /\ 4*u+4*(256-u)<=1024`) STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC])js THEN
    MAP_EVERY(fun j->MAP_EVERY(fun t->SUBGOAL_THEN(pair j t) ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])js)js THEN
    SUBGOAL_THEN `aligned 4 (word pc:int32) /\ aligned 4 (word_add base (word 336):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    prepare "shake" (SPECL[top;pc]shake) THEN prepare "pass" (SPECL[pc;top;a;cs;bits]pass) THEN
    prepare "test" (SPECL(pc::map next js)test) THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(b j,at bufs j)) THEN ABBREV_TAC(mk_eq(d j,at bits j)) THEN
      ABBREV_TAC(mk_eq(old j,prefix k j)) THEN ABBREV_TAC(mk_eq(out j,prefix `k+1` j)) THEN
      MP_TAC(specialize j) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY(fun i->MP_TAC(SPECL[num eta;get m j;get ds j;i] MLDSA_ETA_PREFIX_COUNT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)[k;`k+1`])js THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;pc;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    big "shake" ([`read events s0`;`cp:num`;`ms:num`;`rb:num`;states] @
      (if short then [p 2;flag 0] else []) @ [flag 1;flag 2;flag 3]) 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[state;GSYM mldsa_rv32_eta_block]) THEN
    big "pass" [bufs;`read events s1`] 2 THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(slot j) ASSUME_TAC THENL
     [FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=out j && name_of(fst(strip_comb(lhs(concl th))))="APPEND" then
        let append=lhs(concl th) in let l,r=dest_binop `APPEND:int32 list->int32 list->int32 list` append in
        MP_TAC(SPECL[`s2:riscvstate`;p j;l;r] MLDSA_UNIFORM_MEMORY_APPEND) THEN ASM_REWRITE_TAC[] else failwith "accepted eta words");ALL_TAC])js THEN
    big "test" [`read events s2`] 3 THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[mldsa_rv32_eta_active;MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN
    CONV_TAC flat THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
