(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_copy_sites_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_large.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;

let RV32_KEYPAIR_BODY_RHO_RULE k stmt hash matrix noise core wipe =
  let xs,b = strip_forall(dec_safe_stmt stmt [] (filter (fun q -> not(free_in `kpke_keygen` q)))) in
  let lib,ex = dest_imp b in let sites = rv32_keypair_seed_copies k in
  let claim = list_mk_forall(xs,mk_imp(mk_conj(lib,sites),ex)) in
  let nested = if k=3 then 3648 else 3328 in
  let n = mk_small_numeral in let sp = vsubst[n nested,`n:num`] `word_add base (word n):int32` in
  let off d = WORD_RULE(vsubst[n nested,`n:num`;n d,`d:num`;n(nested-d),`r:num`]
                        `word_sub (word_add base (word n)) (word d):int32 = word_add base (word r)`) in
  let norm = REWRITE_CONV(mlkem512::mlkem768::mlkem1024::LET_DEF::LET_END_DEF::(map off [48;544;(if k=2 then 2912 else 2656);nested])) THENC
             RV32_KEYPAIR_LOCAL_NORM THENC REWRITE_CONV[WORD_ADD_0] in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let call name i args =
    let s = mk_var("s" ^ string_of_int(i-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    REMOVE_THEN name (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC s args) THEN
    ASM_REWRITE_TAC[GSYM(ARITH_RULE `2 EXP 32 = 4294967296`);PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int i) in
  prove(claim,REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    let lib,sites = CONJ_PAIR h in let mf = CONJUNCT1 lib in
    RV32_KEYPAIR_BIND_BLOCK "hash" (MATCH_MP(SPEC_ALL hash) mf) THEN
    RV32_KEYPAIR_BIND_BLOCK "matrix" (MATCH_MP(SPEC_ALL matrix) (if k=3 then h else mf)) THEN
    RV32_KEYPAIR_BIND_BLOCK "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
    RV32_KEYPAIR_BIND_BLOCK "core" (MATCH_MP(SPEC_ALL core) sites) THEN
    RV32_KEYPAIR_BIND_BLOCK "wipe" (MATCH_MP(SPEC_ALL wipe) mf)) THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;C_RETURN;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    MP_TAC(SPEC(vsubst[n k,`k:num`] `APPEND d [word k]:byte list`) LENGTH_MLKEM_G) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    call "hash" 1 [sp;`coins:int32`;`d:byte list`;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    call "matrix" 2 ([sp;`rho:byte list`;`pc:num`] @ (if k=2 then [`val(mc:int32)`] else []) @ [`mr:num`]) THEN
    call "noise" 3 [sp;`sigma:byte list`;`pc:num`;`mr:num`] THEN
    call "core" 4 [sp;`pk:int32`;`sk:int32`;`num_of_bytelist rho`;`pc:num`;`val(mf:int32)`;`mr:num`] THEN
    call "wipe" 5 [sp;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;
