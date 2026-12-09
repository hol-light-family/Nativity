(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_KEYPAIR_PACK_CALLS_TAC k secret public_key =
  let second = if k=2 then 9 else 10 in
  let sym = "mlkem" ^ string_of_int(k*256) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let target = vsubst[mk_small_numeral(layout(sym ^ "_polyvec_tobytes")),`x:num`] `word(pc+x):int32` in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let invoke i target label data =
    let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
    RV32_JALR_STEP_TAC exec target i THEN RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS state THEN
    (if label <> "copy" then ALL_TAC else
      FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY o
                  check(free_in state o concl))) THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    USE_THEN label (fun th -> RV32_RANDOM_CALL_TAC exec label (rv32_keypair_block_args th `s:riscvstate` data) (i+1)) in
  let vec i data = invoke i target "pack" ([`read A0 s`;`read A1 s`] @ data @ [`pc:num`;`val(mc:int32)`;
                                         `mf:num`;`mr:num`;`sp:int32`;`read RA s`]) in
  let copystep = second+8 in
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec [1;2;3] THEN vec 4 secret THEN
    RV32_IMAGE_STEPS_TAC exec (6--(second-1)) THEN vec second public_key THEN
    RV32_IMAGE_STEPS_TAC exec ((second+2)--(copystep-1)) THEN
    invoke copystep `word(pc+plt_memcpy):int32` "copy" [`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`h:num`;`read RA s`];;
