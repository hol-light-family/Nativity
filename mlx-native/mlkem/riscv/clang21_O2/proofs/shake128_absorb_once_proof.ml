(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/shake128_absorb_once_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/clang21_O2/shake128_absorb_once.ml";;

(* The wrapper only supplies the SHAKE128 rate and domain, then tail calls
   the scalar absorb routine with the caller's stack pointer. *)
let MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(let exec = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_shake128_absorb_once_mc (layout_range "mlkem_shake128_absorb_once") in
  prove(MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      let th = MATCH_MP (SPEC_ALL MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) lib in
      let fv,_ = dest_exists(concl th) in
      X_CHOOSE_THEN (mk_var("absorb",type_of fv)) (LABEL_TAC "absorb") th) THEN
    EXISTS_TAC
      `\(st:int32) (m:int32) (n:num) pc (sp:int32) (ra:int32).
          APPEND (absorb st 168 m n 31 pc sp ra:(32 address_uarch_event)list)
                  [EventJump(word(pc+0x6180):int32,word(pc+mlk_keccak_absorb_once),T)]` THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlk_keccak_absorb_once):int32` 6 THEN
    USE_THEN "absorb" (fun th -> KECCAK_IMAGE_CALL_TAC exec th
      [`read events s`;`st:int32`;`168`;`m:int32`;`n:num`;`31`;`M:num`;
       `pc:num`;`addr_memcpy:num`;`addr_randombytes:num`;`sp:int32`;`ra:int32`] 7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC)));;
