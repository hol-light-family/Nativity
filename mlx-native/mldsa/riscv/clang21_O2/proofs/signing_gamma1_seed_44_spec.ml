(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let MLDSA_SIGNING_GAMMA1_INPUT_STMT =
 `!s:riscvstate p. read(memory :> bytes(p,66)) s = read(memory :> bytes(p,64)) s +
       2 EXP 512 * val(read(memory :> bytes16(word_add p (word 64))) s)`;;

let MLDSA_SIGNING_GAMMA1_INPUT = assume_spec MLDSA_SIGNING_GAMMA1_INPUT_STMT;;

(* The sampler copies the 64-byte mask seed four times and appends
   the low and high bytes of the corresponding 16-bit nonce. *)
let mldsa_signing_gamma1_seeds name entry wide =
  let finish=entry+(if wide then 0x90 else 0x8c) in
  let post=if wide then `\sp s. read S1 s = word_add sp (word 1216)` else `\(sp:int32) (s:riscvstate). T` in
  let regs=[`S6`;`S10`;`S11`] @ (if wide then [`S1`] else []) in
  let at tm=rhs(concl((DEPTH_CONV BETA_CONV THENC PURE_REWRITE_CONV[TAUT `T /\ p <=> p`])
    (vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral finish,`finish:num`;
            post,`post:int32->riscvstate->bool`;mk_list(regs,type_of `S1`),mk_var("regs",mk_type("list",[type_of `S1`]))] tm))) in
  prove
 (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !sp pc src.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
    ALL (nonoverlapping (word_add sp (word 832),384)) [src,64;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e ms rb seed (nonce:num->int16).
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read A4 s = src /\ read S9 s = src /\
            read S8 s = word_zx (nonce 0) /\ read S7 s = word_zx (nonce 1) /\
            read S5 s = word_zx (nonce 2) /\ read S1 s = word_zx (nonce 3) /\
            read(memory :> bytes(src,64)) s = seed /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\
            read S6 s = word_add sp (word 0x3a0) /\ read S10 s = word_add sp (word 0x400) /\
            read S11 s = word_add sp (word 0x460) /\
            post sp s /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(832+96*j)),66)) s = seed+2 EXP 512*val(nonce j)) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [src,64;word_add sp (word 832),384;word(pc + got_memcpy),4;ea,el]
                                     [word_add sp (word 832),384])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [memory :> bytes(word_add sp (word 832),384)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let one i =
    let jump = 5+7*i and start = if i=0 then 1 else 7*i in
    let dst = vsubst[mk_small_numeral(832+96*i),`k:num`] `word_add sp (word k):int32` in
    RV32_IMAGE_STEPS_TAC exec (start--(jump-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` jump THEN
    MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;dst;`src:int32`;`word 64:int32`;`seed:num`;`read RA s`] (jump+1) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> let call = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
        X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl call))))) (LABEL_TAC "copy") call) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`ms:num`;`rb:num`] [] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  EVERY(map one (0--3)) THEN RV32_IMAGE_STEPS_TAC exec (28--(if wide then 40 else 39)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MLDSA_SIGNING_GAMMA1_INPUT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[NUM_EXP_CONV `2 EXP 512`] THEN REPEAT CONJ_TAC THENL
   (replicate (AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC(READ_MEMORY_SPLIT_CONV 1) THEN
       REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
       ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC) 4 @
    [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_SEEDS  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_seeds "sign_gamma1_seeds" 0x8704 false);;
