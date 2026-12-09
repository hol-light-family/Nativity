(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_65_87_spec.ml";;

(* Both callers hash tr, the prefix and the message before clearing tr.
   H65 takes an explicit output length. H87 specializes it to 64. *)
let mldsa_verify_internal_hash_mu name entry finish tr_offset dst_offset
    depth hash_entry hash_step hash_return hash_th =
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let num = mk_small_numeral in
  let inst = vsubst [num entry,`start:num`;num finish,`finish:num`;
                     num tr_offset,`tr_offset:num`;num dst_offset,`dst_offset:num`;
                     num depth,`depth:num`] in
  let at offset = vsubst [num offset,`offset:num`] `word(pc+offset):int32` in
  prove (inst `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp prefix n message m (cp:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ n<2 EXP 32 /\ m<2 EXP 32 /\
    ALLPAIRS nonoverlapping [word_sub sp (word depth),depth]
                            [word_add sp (word tr_offset),64;prefix,n;message,m;word_add sp (word dst_offset),64] /\
    ALLPAIRS nonoverlapping [word_add sp (word dst_offset),64; word_add sp (word tr_offset),64;word_sub sp (word depth),depth]
                            [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e tr p msg.
       LENGTH tr=64 /\ LENGTH p=n /\ LENGTH msg=m ==>
       ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+start) /\ read SP s = sp /\ read S7 s = prefix /\ read S6 s = word n /\
             read S4 s = message /\ read S5 s = word m /\
             read(memory :> bytes(word_add sp (word tr_offset),64)) s = num_of_bytelist tr /\
             read(memory :> bytes(prefix,n)) s = num_of_bytelist p /\
             read(memory :> bytes(message,m)) s = num_of_bytelist msg /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+finish) /\ read SP s = sp /\
             read(memory :> bytes(word_add sp (word dst_offset),64)) s =
               num_of_bytelist(mldsa_h (APPEND tr (APPEND p msg)) 64) /\
             read(memory :> bytes(word_add sp (word tr_offset),64)) s = 0 /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta
               [word_add sp (word dst_offset),64;word_add sp (word tr_offset),64;prefix,n;message,m;
                word_sub sp (word depth),depth;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
               [word_add sp (word dst_offset),64;word_add sp (word tr_offset),64;word_sub sp (word depth),depth])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(word_add sp (word dst_offset),64);memory :> bytes(word_add sp (word tr_offset),64);
                    memory :> bytes(word_sub sp (word depth),depth)])`,
  let dst = inst `word_add sp (word dst_offset):int32`
  and traddr = inst `word_add sp (word tr_offset):int32` in
  let final_state = mk_var("s" ^ string_of_int (hash_step+9),`:riscvstate`) in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "hash" (MATCH_MP (SPEC_ALL hash_th) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "hash" (MP_TAC o SPECL [dst;traddr;`64`;`prefix:int32`;`n:num`;`message:int32`;`m:num`;
    `pc:num`;`cp:int32`;`rb:int32`;`sp:int32`;at hash_return]) THEN
  ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH_RULE `64<2 EXP 32`] THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; DISCH_THEN(witness "hash")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
    ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  RV32_IMAGE_STEPS_TAC exec (1--(hash_step-1)) THEN
  RV32_JALR_STEP_TAC exec (at hash_entry) hash_step THEN
  MLDSA_SPONGE_CALL_TAC exec "hash" [`read events s`;`tr:byte list`;`p:byte list`;`msg:byte list`] (hash_step+1) THEN
  RV32_IMAGE_STEPS_TAC exec ((hash_step+2)--(hash_step+7)) THEN
  RV32_JALR_STEP_TAC exec (at (layout "plt_memset")) (hash_step+8) THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;traddr;`word 0:int32`;`word 64:int32`;`read RA s`] (hash_step+9) THEN
  MP_TAC(SPECL [final_state;traddr;`64`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_HASH_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_mu "verify_internal_65_mu_hash"
    0xf65c 0xf6b0 0x8020 0x98a0 576 (layout "mld_H65") 14 0xf694
    MLDSA_NATIVE_H65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_HASH_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_mu "verify_internal_87_mu_hash"
    0x13f6c 0x13fbc 0x108e0 0x108a0 560 (layout "mld_H87") 13 0x13fa0
    MLDSA_NATIVE_H87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
