(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_scalar_refill_spec.ml";;

(* The mathematical round count need not fit a machine word. Only the
   number of accepted coefficients, always at most 256, lives in s4. *)
let MLDSA_UNIFORM_SCALAR_LOOP  = assuming_proofs (fun () ->
  let sp=`sp:int32` and pc=`pc:num` and a=`a:int32` and m=`M:num` and i=`i:num` in
  let inv=`\i s:riscvstate. mldsa_uniform_scalar_state sp a M i s /\
       read events s=APPEND (ENUMERATEL i delta) e /\
       memaccess_inbounds (ENUMERATEL i delta) [word_sub sp (word 320),1384;word(pc + rodata_mld_KeccakF_RoundConstants),192] [word_sub sp (word 320),1384;a,1024]` in
  prove
   (`!sp pc a M. mldsa_uniform_scalar_layout sp a pc /\ mld_rej_uniform_terminates(mld_shake128_stream 34 M) /\
      LENGTH(mldsa_rv32_uniform_words M 0)<256 ==>
     ?delta. !e cp ms rb. ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s=word(pc+0x72f4) /\ mldsa_uniform_scalar_state sp a M 0 s /\ read events s=e)
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s=word(pc+0x735c) /\ mldsa_uniform_scalar_state sp a M (mld_poly_uniform_nblocks(mld_shake128_stream 34 M)) s /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 320),1384;word(pc + rodata_mld_KeccakF_RoundConstants),192]
               [word_sub sp (word 320),1384;a,1024])
       (mldsa_uniform_scalar_frame sp a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `k=mld_poly_uniform_nblocks(mld_shake128_stream 34 M)` THEN
    SUBGOAL_THEN `!i. LENGTH(mldsa_rv32_uniform_words M i)<256 <=> i<k` (LABEL_TAC "active") THENL
     [GEN_TAC THEN EXPAND_TAC "k" THEN MATCH_MP_TAC MLDSA_UNIFORM_LANE_ACTIVE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(GEN i (MATCH_MP(REWRITE_RULE[IMP_CONJ] (SPECL[sp;pc;a;m;i] MLDSA_UNIFORM_SCALAR_REFILL))
                   (ASSUME `mldsa_uniform_scalar_layout sp a pc`))) THEN
    USE_THEN "active" (fun th->CONV_TAC(LAND_CONV(REWRITE_CONV[th;RIGHT_IMP_EXISTS_THM;SKOLEM_THM]))) THEN
    DISCH_THEN(X_CHOOSE_THEN `delta:num->(32 address_uarch_event)list` (LABEL_TAC "round")) THEN
    EXISTS_TAC `ENUMERATEL k (delta:num->(32 address_uarch_event)list)` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[mldsa_uniform_scalar_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_UP2_TAC `k:num` `pc+0x72f4` `pc+0x735c` inv THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[LT_REFL];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ENUMERATEL;APPEND;memaccess_inbounds_def;ALL];
      X_GEN_TAC i THEN STRIP_TAC THEN REMOVE_THEN "round" (fun th->MP_TAC(REWRITE_RULE[mldsa_uniform_scalar_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI]
        (SPECL[`APPEND (ENUMERATEL i (delta:num->(32 address_uarch_event)list)) e`;`cp:num`;`ms:num`;`rb:num`]
          (MATCH_MP(SPEC i th)(ASSUME `i<k`))))) THEN
      MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REWRITE_TAC[SUBSUMED_REFL] THEN BETA_TAC THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i+1<k` THEN ASM_REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC] THEN
        DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]));;
