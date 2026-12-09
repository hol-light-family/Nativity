(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* Encryption samples the transposed matrix. The 16-bit tags in lane order
   are 0, 256, 1, 257, with the row index in the low byte. *)

let RV32_ENC_MATRIX_SEEDS_K2_PROOF () =
  let input i =
    let off = 5152+64*i in
    vsubst[mk_small_numeral off,`off:num`;mk_small_numeral(off+32),`tag:num`;
           mk_small_numeral((i/2) + 256*(i mod 2)),`ij:num`]
     `read(memory :> bytes256 (word_add sp (word off))) s = rho /\
      read(memory :> bytes16 (word_add sp (word tag))) s = word ij` in
  let data = mk_abs(`s:riscvstate`,list_mk_conj(map input (0--3))) in
  let stmt = `?f. !e (sp:int32) (rho:int256) pc.
    aligned 4 (word pc:int32) /\ aligned 4 sp /\
    nonoverlapping (word_add sp (word 5152),226) (word pc,libmlkem_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+0x8de0) /\ read SP s = sp /\
            read S5 s = word_add sp (word 8252) /\ read S7 s = word_add sp (word 5180) /\
            read (memory :> bytes256 (word_add sp (word 8224))) s = rho /\ read events s = e)
       (\s. read PC s = word(pc+mlkem_poly_rej_uniform_x4) /\ read RA s = word(pc+0x8f1c) /\
            read S3 s = word_add sp (word 7200) /\ read S8 s = word 1 /\
            read S7 s = word_add sp (word 6176) /\ read S6 s = word_add sp (word 5152) /\
            C_ARGUMENTS [word_add sp (word 6176);word_add sp (word 6688);
                         word_add sp (word 7200);word_add sp (word 7712);word_add sp (word 5152)] s /\
            SEEDS sp rho s /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
                  memaccess_inbounds es [word_add sp (word 8224),32] [word_add sp (word 5152),226]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3; S6; S7; S8; S9; S10; S11] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 5152),226)])` in
  let stmt = vsubst[list_mk_abs([`sp:int32`;`rho:int256`],data),`SEEDS:int32->int256->riscvstate->bool`] stmt in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_enc" in
  prove(stmt,
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE
       (READ_MEMORY_SPLIT_CONV 3 THENC REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
        DEPTH_CONV NUM_ADD_CONV) o
      check(fun th -> concl th = `read(memory :> bytes256 (word_add sp (word 8224))) s0 = rho`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--78) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_rej_uniform_x4):int32` 79 THEN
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

let RV32_ENC_MATRIX_SEEDS_K2 = assuming_proofs RV32_ENC_MATRIX_SEEDS_K2_PROOF;;
