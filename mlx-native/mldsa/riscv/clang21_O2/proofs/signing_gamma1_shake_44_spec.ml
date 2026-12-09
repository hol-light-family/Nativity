(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_once_x4_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

(* Five SHAKE256 blocks yield 680 bytes per lane. polyz_unpack reads
   the first 576 bytes, including the final group at offsets 567..575. *)
let MLDSA_SIGNING_GAMMA1_STREAM_BYTE_STMT =
 `!M j. j<680 ==>
    word((mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5 DIV 2 EXP (8*j)) MOD 256):byte =
    mld_shake256_stream 66 M j`;;

let MLDSA_SIGNING_GAMMA1_STREAM_BYTE = assume_spec MLDSA_SIGNING_GAMMA1_STREAM_BYTE_STMT;;

let mldsa_signing_gamma1_shake name entry wide =
  let finish=entry+(if wide then 0x54 else 0x64) in
  let jump=if wide then 23 else 27 in
  let pre=if wide then `\sp s. read S1 s = word_add sp (word 1216)` else `\(sp:int32) (s:riscvstate). T` in
  let post=if wide then `\sp s. read S1 s = word_add sp (word 1216)`
           else `\sp s. read S1 s = word_add sp (word 0x4c0) /\ read S5 s = word_add sp (word 0x780) /\
                        read S6 s = word_add sp (word 0xa40) /\ read S7 s = word_add sp (word 0xd00)` in
  let regs=if wide then [] else [`S1`;`S5`;`S6`;`S7`] in
  let at tm=rhs(concl((DEPTH_CONV BETA_CONV THENC PURE_REWRITE_CONV[TAUT `T /\ p <=> p`;GSYM CONJ_ASSOC])
    (vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral finish,`finish:num`;
            pre,`pre:int32->riscvstate->bool`;post,`post:int32->riscvstate->bool`;
            mk_list(regs,type_of `S1`),mk_var("regs",mk_type("list",[type_of `S1`]))] tm))) in
  prove
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==> !sp pc.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALL (nonoverlapping (word_sub sp (word 336),4432)) [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e cp rb M.
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\
            pre sp s /\ read S6 s = word_add sp (word 0x3a0) /\ read S10 s = word_add sp (word 0x400) /\
            read S11 s = word_add sp (word 0x460) /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(832+96*j)),66)) s = (M:num->num) j) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ post sp s /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+704*j)),680)) s =
                mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 (M j)) 5) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_sub sp (word 336),4432;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
             [word_sub sp (word 336),336;word_add sp (word 32),800;word_add sp (word 1216),2816])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 336),336);memory :> bytes(word_add sp (word 32),800);
                   memory :> bytes(word_add sp (word 1216),2816)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let flat = DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let ar = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES] in
  let stack = [WORD_RULE `word_sub (word_add base (word 336)) (word 336):int32 = base`;
               WORD_RULE `word_sub (word_add base (word 336)) (word 48):int32 = word_add base (word 288)`] in
  let normalize th = CONV_RULE (DEPTH_CONV NUM_RED_CONV) (REWRITE_RULE ar (CONV_RULE flat th)) in
  let witness lab th = X_CHOOSE_THEN (mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab o normalize) th in
  let ctx = `word_add base (word 368):int32` and sp = `word_add base (word 336):int32` in
  let simps = stack @ [KECCAK_READ_STATE] @ ar in
  REPEAT GEN_TAC THEN DISCH_THEN(witness "absorb" o MATCH_MP (SPEC_ALL MLDSA_SHAKE256X4_ABSORB_ONCE_SHORT_IMAGE_FULL)) THEN
  witness "squeeze" MLDSA_NATIVE_SHAKE256X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  LABEL_TAC "init" MLDSA_SHAKE256X4_INIT_RETURN THEN
  WORD_FORALL_OFFSET_TAC 336 THEN X_GEN_TAC `base:int32` THEN GEN_TAC THEN REWRITE_TAC(stack @ [ALL;NONOVERLAPPING_CLAUSES]) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  CONV_TAC flat THEN REWRITE_TAC(simps @ [MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`val(mf:int32)`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  SUBGOAL_THEN `aligned 4 (word_add base (word 368):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--2) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_init):int32` 3 THEN
  MLDSA_SIGNING_CALL_TAC exec "init" [`read events s`;`pc:num`;`read RA s`] 4 THEN
  RV32_IMAGE_STEPS_TAC exec (5--11) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_absorb_once):int32` 12 THEN
  MLDSA_SPONGE_CALL_TAC ~simps exec "absorb"
   [`read events s`;ctx;`\j. word_add base (word(1168+96*j)):int32`;`66`;`M:num->num`;`pc:num`;`cp:num`;`rb:num`;sp;`read RA s`] 13 THEN
  RV32_IMAGE_STEPS_TAC exec (14--(jump-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_squeezeblocks):int32` jump THEN
  MLDSA_SPONGE_CALL_TAC ~simps exec "squeeze"
   [`read events s`;ctx;`\j. word_add base (word(1552+704*j)):int32`;`5`;`\j:num. mld_keccak_absorb_once 136 31 66 (M j)`;
    `pc:num`;`cp:num`;`val(mf:int32)`;`rb:num`;sp;`read RA s`] (jump+1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_SHAKE  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_shake "sign_gamma1_shake" 0x8790 false);;
