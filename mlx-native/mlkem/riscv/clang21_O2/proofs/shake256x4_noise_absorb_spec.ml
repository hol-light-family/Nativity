(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_image.ml";;

(* The initialization and absorb calls in mlkem_shake256x4. SP is already
   adjusted, and the 33-byte inputs are in the registers saved by its prologue. *)
let RV32_SHAKE256_X4_NOISE_ABSORB_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f. !e d0 d1 d2 d3 (m:num->num) pc mc mr (sp:int32).
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\
      PAIRWISE nonoverlapping [word_add sp (word 576),800;word_sub sp (word 48),48;word pc,libmlkem_size] /\
      ALLPAIRS nonoverlapping [word_add sp (word 576),800;word_sub sp (word 48),48]
        [d0,33;d1,33;d2,33;d3,33;ea,el]
      ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs)
                (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
             read PC s = word(pc+0x680c) /\ read SP s = sp /\
             read S8 s = d0 /\ read S7 s = d1 /\ read S6 s = d2 /\ read S9 s = d3 /\
             read S10 s = word 33 /\
             read(memory :> bytes(d0,33)) s = m 0 /\ read(memory :> bytes(d1,33)) s = m 1 /\
             read(memory :> bytes(d2,33)) s = m 2 /\ read(memory :> bytes(d3,33)) s = m 3 /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+0x6848) /\ read S4 s = word 136 /\
             read(memory :> bytes(word_add sp (word 576),200)) s =
               val(keccak_absorb_once_state 136 31 33 (m 0)) /\
             read(memory :> bytes(word_add sp (word 776),200)) s =
               val(keccak_absorb_once_state 136 31 33 (m 1)) /\
             read(memory :> bytes(word_add sp (word 976),200)) s =
               val(keccak_absorb_once_state 136 31 33 (m 2)) /\
             read(memory :> bytes(word_add sp (word 1176),200)) s =
               val(keccak_absorb_once_state 136 31 33 (m 3)) /\
             (?es. read events s = APPEND es e /\ es = f d0 d1 d2 d3 pc sp /\
                   memaccess_inbounds es
                    [d0,33;d1,33;d2,33;d3,33;word_add sp (word 576),800;
                     word_sub sp (word 48),48;ea,el;word(pc+got_memset),4]
                    [word_add sp (word 576),800;word_sub sp (word 48),48]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4] ,, MAYCHANGE
          [memory :> bytes(word_add sp (word 576),800);
           memory :> bytes(word_sub sp (word 48),48)])`;;

let rv32_shake256_x4_noise_absorb_rule functional =
  let joint = RV32_SHAKE256_X4_NOISE_ABSORB_FULL_STMT in
  let stmt = if functional then dec_correct_stmt joint else joint in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake256x4" in
  let witness name th =
    let fv,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of fv)) (LABEL_TAC name) th in
  let ctx = `word_add sp (word 576):int32` in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THENC
              DEPTH_CONV NUM_ADD_CONV in
  let lane_offsets = WORD_RULE
    `word_add (word_add x (word 576)) (word 200):int32 = word_add x (word 776) /\
     word_add (word_add x (word 576)) (word 400):int32 = word_add x (word 976) /\
     word_add (word_add x (word 576)) (word 600):int32 = word_add x (word 1176)` in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    let callee = if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
                 else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL in
    let th = MATCH_MP (SPEC_ALL callee) lib in
    if functional then LABEL_TAC "clear" th else witness "clear" th) THEN
  witness "absorb" RV32_SHAKE256_X4_ABSORB33_CORE THEN
  (if functional then ALL_TAC else W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w)))) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
    (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET th))) THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 5 THEN
  USE_THEN "clear" (MP_TAC o SPECL ((if functional then [] else [`read events s5`]) @
    [`pc:num`;ctx;`word 0:int32`;`word 800:int32`;`read RA s5`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
  RISCV_BIGSTEP_TAC exec "s6" THEN
  SUBGOAL_THEN `read(memory :> bytes(word_add sp (word 576),800)) s6 = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC RV32_ABSORB_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY (fun off ->
    MP_TAC(SPECL [ctx;`800`;`0`;mk_small_numeral off;`200`;`s6:riscvstate`] RV32_ABSORB_SLICE) THEN
    ASM_REWRITE_TAC[ARITH;WORD_ADD_0;DIV_0;MOD_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC norm THEN DISCH_TAC) [0;200;400;600] THEN
  RV32_IMAGE_STEPS_TAC exec (7--15) THEN
  RV32_JALR_STEP_TAC exec `word(pc+mlk_keccak_absorb_once_x4):int32` 16 THEN
  RV32_RANDOM_CALL_TAC ~simps:[lane_offsets] exec "absorb"
    [`read events s`;ctx;`d0:int32`;`d1:int32`;`d2:int32`;`d3:int32`;
     `m:num->num`;`pc:num`;`sp:int32`;`read RA s`] 17 THEN
  RULE_ASSUM_TAC(CONV_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY (MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
  (if functional then ALL_TAC else
    W(fun (_,w) -> let _,b = dest_exists w in
    EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
                    (lhs(hd(conjuncts b))))) THEN
  REWRITE_TAC[APPEND;APPEND_NIL;GSYM APPEND_ASSOC] THEN
    CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let RV32_SHAKE256_X4_NOISE_ABSORB = assuming_proofs (fun () -> rv32_shake256_x4_noise_absorb_rule false);;
let RV32_SHAKE256_X4_NOISE_ABSORB_CORRECT = assuming_proofs (fun () -> rv32_shake256_x4_noise_absorb_rule true);;

let RV32_SHAKE256_X4_NOISE_ABSORB_SAFE_STMT =
 dec_safe_stmt RV32_SHAKE256_X4_NOISE_ABSORB_FULL_STMT ["m"]
    (fun clauses -> [hd clauses;el 1 clauses;last clauses]);;

let RV32_SHAKE256_X4_NOISE_ABSORB_SAFE = assume_spec RV32_SHAKE256_X4_NOISE_ABSORB_SAFE_STMT;;
