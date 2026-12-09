(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_contracts.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;

let RV32_ENC_FUNCTIONAL_ENTER_TAC variant exec =
  RV32_FUNCTIONAL_IMPORTS_TAC rv32_enc_derand_correct_contract
    ["rng",MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT] THEN
  MAP_EVERY X_GEN_TAC [`ct:int32`; `ss:int32`;
                        `pk:int32`; `ek:byte list`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `buf:int32`] THEN
  RV32_RANDOM_INTRO_TAC 64 THEN
  (if variant = 512 then ALL_TAC else RV32_RANDOM_ZERO_TAC 64 `depth:num`) THEN
  RV32_IMAGE_STEPS_TAC exec (1--14) THEN
  RV32_JALR_STEP_TAC exec `word(pc+plt_randombytes):int32` 15 THEN
  RV32_RANDOM_CALL_TAC exec "rng"
    [`pc:num`; `read A0 s`; `read A1 s`; `read RA s`] 16;;

let RV32_ENC_FUNCTIONAL_RULE variant stmt =
  let symbol = "mlkem" ^ string_of_int variant ^ "_enc" in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol

  and callee = mk_small_numeral(layout (symbol ^ "_derand")) in
  prove (RV32_FUNCTIONAL_IMPORT_STMT stmt,
    RV32_ENC_FUNCTIONAL_ENTER_TAC variant exec THEN
    ASM_CASES_TAC `read A0 s16 = word 0` THENL
     [RV32_IMAGE_STEPS_TAC exec (17--22) THEN
      RV32_JALR_STEP_TAC exec (vsubst[callee,`callee:num`]
        `word(pc+callee):int32`) 23 THEN
      X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC
        (SPECL [`s23:riscvstate`; `buf:int32`; `32`] RV32_RANDOM_BYTES) THEN
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s23:riscvstate` THEN
      RV32_RANDOM_CALL_TAC exec "derand"
        [`ct:int32`; `ss:int32`; `pk:int32`; `ek:byte list`;
         `buf:int32`; `m:byte list`; `pc:num`; `buf:int32`; `read RA s`] 24 THEN
      RV32_IMAGE_STEPS_TAC exec (25--41) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISCH_TAC THEN EXISTS_TAC `m:byte list` THEN ASM_SIMP_TAC[];
      RV32_IMAGE_STEPS_TAC exec (17--36) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_FUNCTIONAL_IMPORTS = assuming_proofs (fun () ->
  RV32_ENC_FUNCTIONAL_RULE 512 MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_FUNCTIONAL_IMPORTS = assuming_proofs (fun () ->
  RV32_ENC_FUNCTIONAL_RULE 768 MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_FUNCTIONAL_IMPORTS = assuming_proofs (fun () ->
  RV32_ENC_FUNCTIONAL_RULE 1024 MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;
