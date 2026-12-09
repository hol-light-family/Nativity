(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/shake128_absorb_once.ml";;

let RV32_REJ_SCALAR_ABSORB_CORRECT_PROOF () =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_shake128_absorb_once_mc (layout_range "mlkem_shake128_absorb_once") in
  prove(dec_correct_stmt MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      LABEL_TAC "absorb" (MATCH_MP (SPEC_ALL MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT) lib)) THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlk_keccak_absorb_once):int32` 6 THEN
    USE_THEN "absorb" (fun th -> KECCAK_IMAGE_CALL_TAC exec th
      [`st:int32`;`168`;`m:int32`;`n:num`;`31`;`M:num`;
       `pc:num`;`addr_memcpy:num`;`addr_randombytes:num`;`sp:int32`;`ra:int32`] 7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let RV32_REJ_SCALAR_ABSORB_CORRECT = assuming_proofs RV32_REJ_SCALAR_ABSORB_CORRECT_PROOF;;

let rv32_rej_scalar_abi_correct_rule extra abi =
  let stack=rv32_rej_at `lo:int32` in
  let sim=RV32_REJ_SCALAR_EXEC and init=MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake128_init"
  and rel=MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake128_release" in
  let st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let norm=REWRITE_CONV[WORD_RULE `word_sub (word_add lo (word 320)) (word 304):int32=word_add lo (word 16)`] THENC RV32_REJ_NORM_CONV in
  let call exe label traced args n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    USE_THEN label (MP_TAC o CONV_RULE norm o REWRITE_RULE[KECCAK_READ_STATE] o SPECL((if traced then [mk_comb(`read events`,st(n-1))] else []) @ args)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
         REWRITE_CONV[rv32_rej_xof_state;keccak_squeeze] `rv32_rej_xof_state b 0`] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN RISCV_BIGSTEP_TAC exe ("s"^string_of_int n) in
  let clear exe dst len n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    USE_THEN "clear" (MP_TAC o SPECL[`pc:num`;dst;`word 0:int32`;
                     mk_comb(`word:num->int32`,mk_small_numeral len);mk_comb(`read RA`,st(n-1))]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC exe ("s"^string_of_int n) THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] in
  let mask=vsubst[stack(320+extra),`p:int32`;stack 320,`q:int32`] `word_and p (word 4294967264):int32=q` in
  prove(dec_correct_stmt(concl abi),REPEAT GEN_TAC THEN DISCH_THEN(fun lib->
      LABEL_TAC "absorb" (MATCH_MP(SPEC_ALL RV32_REJ_SCALAR_ABSORB_CORRECT) lib) THEN
      LABEL_TAC "clear" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT) lib)) THEN
    bind "sample" RV32_REJ_SCALAR_SAMPLING THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN mask ASSUME_TAC THENL [UNDISCH_TAC `aligned 32 (lo:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN
        W(fun (_,w)->ACCEPT_TAC(BITBLAST_RULE w));ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j)
        (parse_term("S"^string_of_int j))) (0--8) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC sim (1--17) THEN RV32_JALR_STEP_TAC sim `word(pc+mlkem_shake128_init):int32` 18 THEN
    RV32_JALR_STEP_TAC init `word(pc+0xb4a0):int32` 19 THEN RV32_IMAGE_STEPS_TAC sim (20--23) THEN
    RV32_JALR_STEP_TAC sim `word(pc+mlkem_shake128_absorb_once):int32` 24 THEN
    call sim "absorb" false [stack 832;`seed:int32`;`34`;`num_of_bytelist b`;`pc:num`;`mc:num`;`mr:num`;
                      stack 320;rv32_rej_pc 0xb4b4] 25 THEN
    call sim "sample" true [`r:int32`;stack 320;`b:byte list`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`] 26 THEN
    RV32_IMAGE_STEPS_TAC sim [27;28] THEN RV32_JALR_STEP_TAC sim `word(pc+mlkem_shake128_release):int32` 29 THEN
    RV32_IMAGE_STEPS_TAC rel (30--36) THEN RV32_JALR_STEP_TAC rel `word(pc+plt_memset):int32` 37 THEN
    clear rel (stack 832) 224 38 THEN RV32_IMAGE_STEPS_TAC rel (39--41) THEN RV32_JALR_STEP_TAC rel (rv32_rej_pc 0xb604) 42 THEN
    RV32_IMAGE_STEPS_TAC sim (43--47) THEN RV32_JALR_STEP_TAC sim `word(pc+plt_memset):int32` 48 THEN
    clear sim (stack 320) 504 49 THEN RV32_IMAGE_STEPS_TAC sim (50--62) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_REJ_SCALAR_ABI_ALIGNED_CORRECT = assuming_proofs (fun () -> rv32_rej_scalar_abi_correct_rule 0 RV32_REJ_SCALAR_ABI_ALIGNED);;
let RV32_REJ_SCALAR_ABI_REALIGNED_CORRECT = assuming_proofs (fun () -> rv32_rej_scalar_abi_correct_rule 16 RV32_REJ_SCALAR_ABI_REALIGNED);;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
