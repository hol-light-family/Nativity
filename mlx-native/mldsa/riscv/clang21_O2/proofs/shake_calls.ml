(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_SPONGE_INIT_TAC ?(imports=[`cp:num`;`ms:num`;`rb:num`]) preserved =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg) preserved THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS;;

let MLDSA_SPONGE_CALL_TAC ?(simps=[]) ?(side=ALL_TAC) exec label args next =
  let state = mk_var("s" ^ string_of_int(next-1),`:riscvstate`) in
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS state THEN
  MLDSA_SIGNING_CALL_TAC ~simps ~side exec label args next;;
