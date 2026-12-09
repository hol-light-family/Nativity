(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;

let RV32_INDCPA_MATRIX_SEEDS_RULE exec rhooff jump stmt =
  prove(stmt,
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE
       (READ_MEMORY_SPLIT_CONV 3 THENC REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
        DEPTH_CONV NUM_ADD_CONV) o
      check(fun th -> concl th = vsubst[mk_small_numeral rhooff,`off:num`] `read(memory :> bytes256 (word_add sp (word off))) s0 = rho`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--(jump-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_rej_uniform_x4):int32` jump THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     (replicate (CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN
          REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
          ASM_REWRITE_TAC[]) 4 @
     [W(fun (_,w) -> let _,b = dest_exists w in
          let actual = lhs(hd(conjuncts b)) in
          EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] actual)) THEN
      REWRITE_TAC[APPEND] THEN CONJ_TAC THENL [UNIFY_REFL_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]]));;
