(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* Calls made with the local SP fixed. The image tracker carries the GOT
   and instruction segment through the stores summarized by each callee. *)
let rv32_keypair_offset_conv tm =
  if is_binary "+" tm && is_numeral(lhand tm) && is_binary "+" (rand tm) && is_numeral(lhand(rand tm))
  then (REWR_CONV ADD_ASSOC THENC LAND_CONV NUM_ADD_CONV) tm else fail();;

let RV32_KEYPAIR_LOCAL_NORM =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES] THENC
  DEPTH_CONV WORD_NUM_RED_CONV THENC REWRITE_CONV[ADD_CLAUSES] THENC DEPTH_CONV rv32_keypair_offset_conv;;

let RV32_KEYPAIR_LOCAL_CALL_TAC exec first jump callee label args =
  let s = mk_var("s" ^ string_of_int jump,`:riscvstate`) in
  let target = vsubst[mk_small_numeral(layout callee),`x:num`] `word(pc+x):int32` in
  RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN RV32_JALR_STEP_TAC exec target jump THEN
  RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN
  RULE_ASSUM_TAC(CONV_RULE RV32_KEYPAIR_LOCAL_NORM) THEN
  USE_THEN label (MP_TAC o CONV_RULE RV32_KEYPAIR_LOCAL_NORM o SPECL(map (vsubst[s,`s:riscvstate`])
    (`read events s`::args))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(jump+1));;

let RV32_KEYPAIR_LOCAL_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;

let RV32_KEYPAIR_LOCAL_TRACE_TAC =
  W(fun (_,w) -> let _,b = dest_exists w in
     EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
  REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
   [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];;

let RV32_KEYPAIR_GHOST_TAC name p count s =
  let v = mk_var(name,`:num->int16`) in
  let coeff = vsubst[p,`a:int32`;s,`s:riscvstate`] `read(memory :> bytes16(word_add a (word(2*i)))) (s:riscvstate)` in
  let coeff = rhs(concl(RV32_KEYPAIR_LOCAL_NORM coeff)) in
  let eq = mk_eq(coeff,mk_comb(v,`i:num`)) in
  let fact = mk_forall(`i:num`,mk_imp(vsubst[mk_small_numeral count,`n:num`] `i<n`,eq)) in
  SUBGOAL_THEN (mk_exists(v,fact)) (X_CHOOSE_TAC v) THENL
   [EXISTS_TAC(mk_abs(`i:num`,coeff)) THEN REWRITE_TAC[];ALL_TAC];;
