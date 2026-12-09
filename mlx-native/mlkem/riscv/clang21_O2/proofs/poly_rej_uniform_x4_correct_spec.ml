(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;
needs "lib/riscv/calls.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/image_memory.ml";;
needs "lib/riscv/steps.ml";;
needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_entry_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_initial_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_round_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_sampling_spec.ml";;
needs "mlkem/riscv/lib/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_image.ml";;
needs "mlkem/riscv/lib/random_wrapper.ml";;
needs "mlkem/riscv/lib/rej_uniform_inline.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_rule_spec.ml";;

(* The functional memset contract suffices for the zero starting state
   and release. The SHAKE and filtering subproofs have public traces. *)
let RV32_REJ_X4_ABSORB34_CORRECT_PROOF () =
  let all f=map f (0--3) in
  let ptr j=mk_var("d"^string_of_int j,`:int32`) in
  let intro=[`a:int32`] @ all ptr @ [`m:num->num`;`pc:num`;`mc:num`;`mr:num`] in
  let exec=RV32_REJ_ABSORB4_EXEC in
  let witness name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  prove(dec_correct_stmt(concl RV32_REJ_X4_ABSORB34),REPEAT GEN_TAC THEN DISCH_THEN(fun ext->LABEL_TAC "clear"
      (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT) ext)) THEN
    witness "core" RV32_REJ_X4_ABSORB34_CORE THEN MAP_EVERY X_GEN_TAC intro THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALL;PAIRWISE;ALLPAIRS;APPEND;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (parse_term("S"^string_of_int j))) (0--5) THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--17) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 18 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s18:riscvstate` THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET th))) THEN
    USE_THEN "clear" (MP_TAC o SPECL[`pc:num`;`a:int32`;`word 0:int32`;`word 800:int32`;`read RA s18`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC exec "s19" THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes(a,800)) s19=0` ASSUME_TAC THENL
     [MATCH_MP_TAC RV32_ABSORB_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY(fun j ->
      MP_TAC(SPECL[`a:int32`;`800`;`0`;mk_small_numeral(200*j);`200`;`s19:riscvstate`] RV32_ABSORB_SLICE) THEN
      ASM_REWRITE_TAC[ARITH;WORD_ADD_0;DIV_0;MOD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) (0--3) THEN
    RV32_IMAGE_STEPS_TAC exec (20--35) THEN RV32_JALR_STEP_TAC exec `word(pc+mlk_keccak_absorb_once_x4):int32` 36 THEN
    RV32_RANDOM_CALL_TAC exec "core" ([`read events s`;`a:int32`] @ all ptr @
      [`m:num->num`;`pc:num`;`word_add sp (word 48):int32`;`ra:int32`]) 37 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32=sp`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let RV32_REJ_X4_ABSORB34_CORRECT = assuming_proofs RV32_REJ_X4_ABSORB34_CORRECT_PROOF;;

let rv32_rej_x4_abi_correct_rule adjustment abi =
  let pc=`pc:num` and all=rv32_rej_four in
  let stack=rv32_rej_at `lo:int32` in
  let local=stack 384 and d=all rv32_rej_out in
  let src j=rv32_rej_at `seed:int32` (64*j) in
  let exec=RV32_REJ_X4_EXEC and rel=RV32_REJ_RELEASE4_EXEC in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let ev n=mk_comb(`read events`,st n) in
  let norm=RV32_REJ_NORM_CONV in
  let fix=WORD_RULE `word_sub (word_add lo (word 384)) (word 336):int32=word_add lo (word 48) /\
                     word_sub (word_add lo (word 384)) (word 48):int32=word_add lo (word 336)` in
  let call label traced args n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    USE_THEN label (MP_TAC o CONV_RULE norm o REWRITE_RULE[fix;RV32_REJ_XOF_ZERO] o BETA_RULE o SPECL((if traced then [ev(n-1)] else []) @ args)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let clear exe reg size n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET th))) THEN
    USE_THEN "clear" (MP_TAC o SPECL[pc;reg;`word 0:int32`;mk_comb(`word:num->int32`,mk_small_numeral size);
                  mk_comb(`read RA`,st(n-1))]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC exe ("s"^string_of_int n) THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] in
  let mask=vsubst[stack (384+adjustment),`p:int32`;local,`q:int32`] `word_and p (word 4294967264):int32=q` in
  prove(dec_correct_stmt(concl abi),REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
    LABEL_TAC "clear" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT) ext) THEN
    LABEL_TAC "absorb" (MATCH_MP(SPEC_ALL RV32_REJ_X4_ABSORB34_CORRECT) ext)) THEN
    witness "sample" RV32_REJ_X4_SAMPLING THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;APPEND;ALLPAIRS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN SUBGOAL_THEN mask ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 32 (lo:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN W(fun (_,w)->ACCEPT_TAC(BITBLAST_RULE w));ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j)
       (parse_term("S"^string_of_int j))) (0--11) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--24) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_init):int32` 25 THEN
    RV32_JALR_STEP_TAC RV32_REJ_X4_INIT_EXEC `word(pc+0xaee4):int32` 26 THEN
    RV32_IMAGE_STEPS_TAC exec (27--33) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_absorb_once):int32` 34 THEN
    call "absorb" false ([stack 416] @ all src @ [`\j. num_of_bytelist ((inp:num->byte list) j)`;pc;`mc:num`;`mr:num`;
                                           local;rv32_rej_pc 0xaf04]) 35 THEN
    call "sample" true (d @ [local;`inp:num->byte list`;pc;`mc:num`;`val(mf:int32)`;`mr:num`]) 36 THEN
    RV32_IMAGE_STEPS_TAC exec (37--38) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_release):int32` 39 THEN
    RV32_IMAGE_STEPS_TAC rel (40--46) THEN RV32_JALR_STEP_TAC rel `word(pc+plt_memset):int32` 47 THEN
    clear rel (stack 416) 800 48 THEN RV32_IMAGE_STEPS_TAC rel (49--51) THEN
    RV32_JALR_STEP_TAC rel `word(pc+0xb3fc):int32` 52 THEN
    RV32_IMAGE_STEPS_TAC exec (53--58) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 59 THEN
    clear exec (stack 1216) 2048 60 THEN RV32_IMAGE_STEPS_TAC exec (61--76) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_REJ_X4_ABI_ALIGNED_CORRECT = assuming_proofs (fun () -> rv32_rej_x4_abi_correct_rule 0 RV32_REJ_X4_ABI_ALIGNED);;
let RV32_REJ_X4_ABI_REALIGNED_CORRECT = assuming_proofs (fun () -> rv32_rej_x4_abi_correct_rule 16 RV32_REJ_X4_ABI_REALIGNED);;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
