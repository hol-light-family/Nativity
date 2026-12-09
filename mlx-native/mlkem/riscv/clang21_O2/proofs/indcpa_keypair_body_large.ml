(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_large_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_wipes_spec.ml";;

let RV32_INDCPA_KEYPAIR_BODY_LARGE_RULE ?(functional=false) k matrix noise core wipe hash =
  let nested,first,last,params,regs = match k with
   | 3 -> 3648,0xbb60,0xbfa0,`mlkem768`,[`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`]
   | 4 -> 3328,0x2fec,0x36a8,`mlkem1024`,[`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`]
   | _ -> fail() in
  let sec = 32+256*k and err = 32+1280*k in
  let len = nested+160+1792*k+512*k*k in
  let at = vsubst([params,`params:num#num#num#num#num`;mk_list(regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] @ map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["k",k;"nestsz",nested;"len",len;"first",first;"last",last;"pre",384*k;"pksize",384*k+32]) in
  let claim = at `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
  ?f. !e base pk sk coins d rho sigma pc mr.
   aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
   aligned 32 base /\ aligned 4 mf /\ aligned 4 mc /\ LENGTH d = 32 /\
   mlkem_g(APPEND d [word k]) = rho,sigma /\
   (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
   ((k=4) ==> ~(word_add base (word 5920) = word 0) /\ ~(word_add base (word 10016) = word 0)) /\
   PAIRWISE nonoverlapping [base,len;pk,pksize;sk,pre] /\
   ALLPAIRS nonoverlapping [base,len;pk,pksize;sk,pre] [word pc,libmlkem_size;ea,el] ==>
   ensures riscv
    (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
         read PC s = word(pc+first) /\ read SP s = word_add base (word nestsz) /\
         read S1 s = pk /\ read S2 s = sk /\ read A2 s = coins /\
         read(memory :> bytes(coins,32)) s = num_of_bytelist d /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
    (\s. read PC s = word(pc+last) /\ C_RETURN s = word 0 /\
         read(memory :> bytes(sk,pre)) s = num_of_bytelist(SND(kpke_keygen params d)) /\
         read(memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(kpke_keygen params d)) /\
         read(memory :> bytes(word_add pk (word pre),32)) s = num_of_bytelist rho /\
         (?es. read events s = APPEND es e /\ es = f base pk sk coins pc rho /\
           memaccess_inbounds es [base,len;pk,pksize;sk,pre;coins,32;ea,el;word(pc+got_memset),4;word(pc+got_memcpy),4;
                                  word(pc+rodata_mlk_KeccakF_RoundConstants),192;word(pc+rodata_mlk_zetas),256]
                                 [base,len;pk,pksize;sk,pre]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
      MAYCHANGE [memory :> bytes(base,len);memory :> bytes(pk,pksize);memory :> bytes(sk,pre)])` in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let ptr i = vsubst[mk_small_numeral i,`i:num`] `word_add base (word i):int32` in let sp = ptr nested in
  let offsets = map(fun n -> WORD_RULE(vsubst[mk_small_numeral nested,`d:num`;mk_small_numeral n,`n:num`;mk_small_numeral(nested-n),`m:num`]
    `word_sub (word_add base (word d)) (word n):int32 = word_add base (word m)`)) [48;544;2656;nested] in
  let norm = REWRITE_CONV(mlkem768::mlkem1024::LET_DEF::LET_END_DEF::offsets) THENC RV32_KEYPAIR_LOCAL_NORM THENC REWRITE_CONV[WORD_ADD_0] in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let call lab idx args =
    let s = mk_var("s" ^ string_of_int(idx-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    REMOVE_THEN lab (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC s args) THEN
    ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int idx) in
  let cbd off first =
    let tm = vsubst[mk_small_numeral(nested+off),`off:num`;mk_small_numeral k,`k:num`;
      (if first then `j:num` else vsubst[mk_small_numeral k,`k:num`] `k+j:num`),`nonce:num`]
     `j<k /\ i<256 ==> (ival(read(memory :> bytes16(word_add base (word(off+512*j+2*i)))) (s3:riscvstate)) ==
      coeff i (mlkem_cbd 2 (mlkem_prf 2 sigma (word nonce)))) (mod &3329) /\
      abs(ival(read(memory :> bytes16(word_add base (word(off+512*j+2*i)))) s3)) <= &8191` in
    SUBGOAL_THEN(list_mk_forall([`j:num`;`i:num`],rhs(concl(norm tm)))) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> let row = MATCH_MP (SPEC `j:num` (check(free_in(mk_small_numeral(nested+off)) o concl) th))
                                        (ASSUME(at `j<k`)) in MP_TAC(SPEC `i:num` row)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] in
  prove(rv32_keypair_block_stmt functional (rhs(concl(norm claim))),REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    bind "hash" (MATCH_MP(SPEC_ALL hash) (CONJUNCT1 lib)) THEN
    bind "matrix" (MATCH_MP(SPEC_ALL matrix) lib) THEN bind "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
    bind "core" (MATCH_MP(SPEC_ALL core) (CONJUNCT2 lib)) THEN bind "wipe" (MATCH_MP(SPEC_ALL wipe) (CONJUNCT1 lib))) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;C_RETURN;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    MP_TAC(SPEC (at `APPEND d [word k]:byte list`) LENGTH_MLKEM_G) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    call "hash" 1 [sp;`coins:int32`;`d:byte list`;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    call "matrix" 2 [sp;`rho:byte list`;`pc:num`;`mr:num`] THEN
    call "noise" 3 [sp;`sigma:byte list`;`pc:num`;`mr:num`] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN cbd sec true THEN cbd err false THEN
    call "core" 4 [sp;`pk:int32`;`sk:int32`;`d:byte list`;`rho:byte list`;`sigma:byte list`;`pc:num`;`val(mf:int32)`;`mr:num`] THEN
    call "wipe" 5 [sp;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;
