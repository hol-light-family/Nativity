(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_wipes_spec.ml";;

let RV32_INDCPA_KEYPAIR_BODY_K2_STMT =
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
  ?f. !e base pk sk coins d rho sigma pc mr.
   aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
   aligned 32 base /\ aligned 4 mf /\ aligned 4 mc /\ LENGTH d = 32 /\
   mlkem_g(APPEND d [word 2]) = rho,sigma /\
   (!r j. r<2 /\ j<2 ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
   ~(word_add base (word 6432) = word 0) /\
   PAIRWISE nonoverlapping [base,9120;pk,800;sk,768] /\
   ALLPAIRS nonoverlapping [base,9120;pk,800;sk,768] [word pc,libmlkem_size;ea,el] ==>
   ensures riscv
    (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
         read PC s = word(pc+0x86cc) /\ read SP s = word_add base (word 3328) /\
         read S1 s = pk /\ read S2 s = sk /\ read A2 s = coins /\
         read(memory :> bytes(coins,32)) s = num_of_bytelist d /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
    (\s. read PC s = word(pc+0x8ba0) /\ C_RETURN s = word 0 /\
         read(memory :> bytes(sk,768)) s = num_of_bytelist(SND(kpke_keygen (2,3,2,10,4) d)) /\
         read(memory :> bytes(pk,800)) s = num_of_bytelist(FST(kpke_keygen (2,3,2,10,4) d)) /\
         read(memory :> bytes(word_add pk (word 768),32)) s = num_of_bytelist rho /\
         (?es. read events s = APPEND es e /\ es = f base pk sk coins pc rho /\
           memaccess_inbounds es [base,9120;pk,800;sk,768;coins,32;ea,el;word(pc+got_memset),4;word(pc+got_memcpy),4;
                                  word(pc+rodata_mlk_KeccakF_RoundConstants),192;word(pc+rodata_mlk_zetas),256]
                                 [base,9120;pk,800;sk,768]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(base,9120);memory :> bytes(pk,800);memory :> bytes(sk,768)])`;;

let RV32_INDCPA_KEYPAIR_BODY_K2_RULE ?(functional=false) hash matrix noiseblock core wipe =
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_keypair_derand" in
  let sp = `word_add base (word 3328):int32` in
  let offsets = map(fun n -> WORD_RULE(vsubst[mk_small_numeral n,`n:num`;mk_small_numeral(3328-n),`m:num`]
    `word_sub (word_add base (word 3328)) (word n):int32 = word_add base (word m)`)) [48;544;2912;3328] in
  let norm = REWRITE_CONV(LET_DEF::LET_END_DEF::offsets) THENC RV32_KEYPAIR_LOCAL_NORM THENC REWRITE_CONV[WORD_ADD_0] in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let call lab idx args =
    let s = mk_var("s" ^ string_of_int(idx-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN
    REMOVE_THEN lab (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC s args) THEN
    ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int idx) in
  let noise first =
    let j = if first then `j:num` else `2+j` in
    MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[j;`i:num`] o check((fun c -> free_in `mlkem_cbd` c && free_in `4` c) o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `j<2 ==> j<4 /\ 2+j<4 /\ ~(2+j<2)`;ARITH_RULE `(2+j)-2=j`;
      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] THEN
    CONV_TAC (DEPTH_CONV rv32_keypair_offset_conv) THEN REWRITE_TAC[IMP_CONJ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC in
  prove(rv32_keypair_block_stmt functional RV32_INDCPA_KEYPAIR_BODY_K2_STMT,REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    bind "hash" (MATCH_MP(SPEC_ALL hash) (CONJUNCT1 lib)) THEN
    bind "matrix" (MATCH_MP(SPEC_ALL matrix) (CONJUNCT1 lib)) THEN
    bind "noise" (MATCH_MP(SPEC_ALL noiseblock) lib) THEN
    bind "core" (MATCH_MP(SPEC_ALL core) (CONJUNCT2 lib)) THEN
    bind "wipe" (MATCH_MP(SPEC_ALL wipe) (CONJUNCT1 lib))) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;C_RETURN;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    MP_TAC(SPEC `APPEND d [word 2]:byte list` LENGTH_MLKEM_G) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    call "hash" 1 [sp;`coins:int32`;`d:byte list`;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    call "matrix" 2 [sp;`rho:byte list`;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    call "noise" 3 [sp;`sigma:byte list`;`pc:num`;`mr:num`] THEN
    SUBGOAL_THEN `!r. r<2 ==> !i. i<512 ==> read(memory :> bytes16(word_add base (word(6944+1024*r+2*i)))) s3 =
                           rv32_keypair_mword rho r i` ASSUME_TAC THENL
     [X_GEN_TAC `r:num` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`2*r+i DIV 256`;`i MOD 256`] o check(free_in `mlkem_sample_ntt` o concl)) THEN
      ASM_SIMP_TAC[ARITH_RULE `r<2 /\ i<512 ==> 2*r+i DIV 256<4 /\ i DIV 256<2 /\ i MOD 256<256`;
        DIV_MOD_ADD_LT;rv32_keypair_mword;ARITH_RULE `512*(2*r+i DIV 256)+2*(i MOD 256)=1024*r+2*i`;
        GSYM ADD_ASSOC;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN MESON_TAC[IWORD_IVAL]; ALL_TAC] THEN
    SUBGOAL_THEN `!j i. j<2 /\ i<256 ==> (ival(read(memory :> bytes16(word_add base (word(3872+512*j+2*i)))) s3) ==
          coeff i (mlkem_cbd 3 (mlkem_prf 3 sigma (word j)))) (mod &3329) /\
          abs(ival(read(memory :> bytes16(word_add base (word(3872+512*j+2*i)))) s3)) <= &8191` ASSUME_TAC THENL
     [noise true;ALL_TAC] THEN
    SUBGOAL_THEN `!j i. j<2 /\ i<256 ==> (ival(read(memory :> bytes16(word_add base (word(5920+512*j+2*i)))) s3) ==
          coeff i (mlkem_cbd 3 (mlkem_prf 3 sigma (word(2+j))))) (mod &3329) /\
          abs(ival(read(memory :> bytes16(word_add base (word(5920+512*j+2*i)))) s3)) <= &8191` ASSUME_TAC THENL
     [noise false;ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN
    call "core" 4 [sp;`pk:int32`;`sk:int32`;`d:byte list`;`rho:byte list`;`sigma:byte list`;`pc:num`;`val(mf:int32)`;`mr:num`] THEN
    call "wipe" 5 [sp;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_BODY_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_BODY_K2_RULE
  MLKEM512_INDCPA_KEYPAIR_HASH_FULL RV32_INDCPA_MATRIX_K2_FULL RV32_INDCPA_NOISE_K2_FULL
  RV32_INDCPA_KEYPAIR_CORE_K2 RV32_INDCPA_KEYPAIR_WIPES_K2);;
