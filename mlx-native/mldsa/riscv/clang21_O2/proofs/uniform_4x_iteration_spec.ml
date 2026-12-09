(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_refill_group_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_refill_shake_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_dispatch_spec.ml";;

let mldsa_rv32_uniform_active = new_definition
 `mldsa_rv32_uniform_active M i <=>
   ?j. j<4 /\ LENGTH(mldsa_rv32_uniform_words (M j) i)<256`;;

let mldsa_rv32_uniform_state = new_definition
 `mldsa_rv32_uniform_state M i =
   keccak_squeeze (5+i) (mld_keccak_absorb_once 168 31 34 M)`;;

let mldsa_rv32_uniform_lane_counts m i =
  let cs=map(fun j->vsubst[m,`M:num->num`;i,`i:num`;mk_small_numeral j,`j:num`]
    `LENGTH(mldsa_rv32_uniform_words ((M:num->num) j) i)`) (0--3) in
  let eq r x=mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],mk_icomb(`word:num->int32`,x)) in
  list_mk_conj(map2 eq [`S10`;`S11`;`S6`;`S7`] cs @
    map2 eq [`S1`;`S8`;`S4`;`A2`] (map(fun c->vsubst[c,`c:num`] `bitval(c<256)`) cs));;

let mldsa_rv32_uniform_loopstate =
  let counts=mk_abs(`s:riscvstate`,mldsa_rv32_uniform_lane_counts `M:num->num` `i:num`) in
  new_definition(vsubst[counts,`counts:riscvstate->bool`]
   `mldsa_rv32_uniform_loopstate sp a M i (s:riscvstate) <=>
     read SP s=sp /\ read S2 s=word 8380416 /\ read S3 s=word 165 /\ read S5 s=word 256 /\
     read S9 s=word_add sp (word 866) /\ counts s /\
     (!j. j<4 ==> read(memory :> bytes32(word_add sp (word(40+4*j)))) s=a j) /\
     read(memory :> bytes32(word_add sp (word 56))) s=word_add sp (word 3456) /\
     read(memory :> bytes32(word_add sp (word 32))) s=word_add sp (word 3457) /\
     read(memory :> bytes32(word_add sp (word 36))) s=word_add sp (word 3458) /\
     (!j. j<4 ==> read(memory :> wbytes(word_add sp (word(64+200*j)))) s=mldsa_rv32_uniform_state (M j) i) /\
     (!j. j<4 ==> let l=mldsa_rv32_uniform_words (M j) i in
              read(memory :> bytes(a j,4*LENGTH l)) s=num_of_wordlist l)`);;

let mldsa_rv32_uniform_frame = new_definition
 `mldsa_rv32_uniform_frame sp (a:num->int32) =
    MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4;S6;S7;S8;S10;S11] ,,
    MAYCHANGE [memory :> bytes(word_sub sp (word 336),336);memory :> bytes(word_add sp (word 60),4236);
               memory :> bytes(a 0,1024);memory :> bytes(a 1,1024);memory :> bytes(a 2,1024);memory :> bytes(a 3,1024)]`;;

let MLDSA_UNIFORM_4X_REFILL_ITERATION  = assuming_proofs (fun () ->
  let nums=0--3 and num=mk_small_numeral and sp=`sp:int32` in
  let a=`a:num->int32` and m=`M:num->num` in
  let ap f j=mk_comb(f,num j) in
  let var n ty j=mk_var(n^string_of_int j,ty) in
  let p=var "p" `:int32` and old=var "old" `:int32 list` and next=var "new" `:int32 list` and b=var "buf" `:num` in
  let l j t=vsubst[ap m j,`v:num`;t,`t:num`] `mldsa_rv32_uniform_words v t` in
  let len x=mk_icomb(`LENGTH:int32 list->num`,x) in
  let rr=`[word_sub sp (word 336):int32,4632;word(pc + rodata_mld_KeccakF_RoundConstants),192]` in
  let wr=`[word_sub sp (word 336):int32,336;word_add sp (word 60),4236;
           (a:num->int32) 0,1024;a 1,1024;a 2,1024;a 3,1024]` in
  let stmt=list_mk_forall([sp;`pc:num`;a;m;`i:num`],vsubst[rr,`rr:(int32#num)list`;wr,`wr:(int32#num)list`]
   `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    (!j. j<4 ==> aligned 4 (a j)) /\ PAIRWISE nonoverlapping [a 0,1024;a 1,1024;a 2,1024;a 3,1024] /\
    ALLPAIRS nonoverlapping (CONS (word_sub sp (word 336),4632) [a 0,1024;a 1,1024;a 2,1024;a 3,1024]) [word pc,libmldsa_size] /\
    ALL (nonoverlapping (word_sub sp (word 336),4632)) [a 0,1024;a 1,1024;a 2,1024;a 3,1024] ==>
    ?delta. !e cp ms rb. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=word(pc+0x7658) /\ mldsa_rv32_uniform_loopstate sp a M i s /\ read events s=e)
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s=(if mldsa_rv32_uniform_active M (i+1) then word(pc+0x7658) else word(pc+0x7830)) /\
          mldsa_rv32_uniform_loopstate sp a M (i+1) s /\ read events s=APPEND delta e /\ memaccess_inbounds delta rr wr)
     (mldsa_rv32_uniform_frame sp a)`) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open uniform iteration" in
  let exec=MLDSA_SIGNING_EXEC "mldsa_uniform_refill_iteration" (0x7658,0x7830) in
  let top=`word_add base (word 336):int32` and stack=WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32=base` in
  let ar=[stack;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE (DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE ar o CONV_RULE flat o
    REWRITE_RULE[mldsa_rv32_uniform_loopstate;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let cs=`\j:num. LENGTH(mldsa_rv32_uniform_words (M j) i)` in
  let bs=`\j:num. mldsa_rv32_uniform_blocks (M j) (5+i) 1` in
  let prepare lab th =
    MP_TAC(norm th) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var(lab,`:(32 address_uarch_event)list`)) (LABEL_TAC lab)) in
  let big lab xs n=REMOVE_THEN lab (MP_TAC o norm o SPECL xs) THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let arstate=prove(`keccak_squeeze 1 (mldsa_rv32_uniform_state x i)=mldsa_rv32_uniform_state x (i+1)`,
    REWRITE_TAC[mldsa_rv32_uniform_state;MLD_KECCAK_SQUEEZE_ADD;ARITH_RULE `1+(5+i)=5+(i+1)`]) in
  let arblock=prove(`mldsa_rv32_squeeze_blocks 168 (mldsa_rv32_uniform_state x i) 1=mldsa_rv32_uniform_blocks x (5+i) 1`,
    REWRITE_TAC[mldsa_rv32_uniform_state;mldsa_rv32_uniform_blocks]) in
  let sizeq j k = vsubst[p j,`p:int32`;p k,`q:int32`;len(old j),`n:num`;len(old k),`c:num`]
    `nonoverlapping (p:int32,4*n) (word_add q (word(4*c)),4*(256-c))` in
  let special j = CONV_RULE(TOP_DEPTH_CONV let_CONV)(SPECL[ap m j;`i:num`] MLDSA_UNIFORM_REFILL_MODEL) in
  let slot j=vsubst[p j,`p:int32`;next j,`l:int32 list`]
    `read(memory :> bytes(p,4*LENGTH l)) (s2:riscvstate)=num_of_wordlist (l:int32 list)` in
  prove(stmt,WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mldsa_rv32_uniform_loopstate;mldsa_rv32_uniform_frame;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;
       MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN CONV_TAC flat THEN REWRITE_TAC ar THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(p j,ap a j)) THEN ABBREV_TAC(mk_eq(old j,l j `i:num`)) THEN
      ABBREV_TAC(mk_eq(next j,l j `i+1`)) THEN ABBREV_TAC(mk_eq(b j,rhs(concl(BETA_CONV(mk_comb(bs,num j))))))) nums THEN
    STRIP_TAC THEN MAP_EVERY(fun j->MAP_EVERY(fun t->MP_TAC(SPECL[ap m j;t] MLDSA_UNIFORM_WORDS_BOUND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) [`i:num`;`i+1`] THEN
      MP_TAC(special j) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN(vsubst[len(old j),`n:num`] `4*n<=1024 /\ 4*n+4*(256-n)<=1024`) STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC;ALL_TAC]) nums THEN
    MAP_EVERY(fun j->MAP_EVERY(fun k->SUBGOAL_THEN(sizeq j k) ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])nums)nums THEN
    SUBGOAL_THEN `aligned 4 (word pc:int32) /\ aligned 4 (word_add base (word 336):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    prepare "shake" (SPECL [top;`pc:num`] MLDSA_UNIFORM_4X_REFILL_SHAKE) THEN
    prepare "pass" (SPECL [`pc:num`;top;a;cs;bs] MLDSA_UNIFORM_4X_REFILL_PASSES) THEN
    prepare "test" (SPECL (`pc:num`::map(len o next)nums) MLDSA_UNIFORM_4X_REFILL_DISPATCH) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    big "shake" [`read events s0`;`cp:num`;`ms:num`;`rb:num`;`\j:num. mldsa_rv32_uniform_state (M j) i`;
      vsubst[len(old 3),`n:num`] `word(bitval(n<256)):int32`] 1 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[arstate;arblock]) THEN
    big "pass" [`read events s1`] 2 THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(slot j) ASSUME_TAC THENL
     [FIRST_ASSUM(fun th->if is_eq(concl th) && rhs(concl th)=next j && name_of(fst(strip_comb(lhs(concl th))))="APPEND" then SUBST1_TAC(SYM th)
       else failwith "accepted words") THEN MATCH_MP_TAC MLDSA_UNIFORM_MEMORY_APPEND THEN ASM_REWRITE_TAC[];ALL_TAC])nums THEN
    big "test" [`read events s2`] 3 THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[mldsa_rv32_uniform_active;MESON[] `(?j:num. j<4 /\ P j) <=> ~(!j. j<4 ==> ~P j)`] THEN
    CONV_TAC flat THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
