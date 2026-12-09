(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* pack_sig_c tail-calls the imported memcpy with the actual c-tilde
   length. The return address belongs to its own caller. *)
let mldsa_signing_pack_sig_c level entry size =
  let name = Printf.sprintf "pack_sig_c_%d" level in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+12) in
  let at = vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral (entry+8),`jump:num`;
                  mk_small_numeral size,`size:num`] in
  prove(at `!mc ea el ev. memcpy_full_contract mc ea el ev ==> ?trace. !e sig src x pc sp ra.
    aligned 4 (word pc:int32) /\ aligned 4 mc /\ aligned 16 sp /\ aligned 4 ra /\
    ALL (nonoverlapping (sig,size)) [src,size;ea,el]
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;src] s /\ read (memory :> bytes(ea,el)) s = ev /\
           read (memory :> bytes32(word(pc + got_memcpy))) s = mc /\
           read (memory :> bytes(src,size)) s = x /\ read events s = e)
      (\s. read PC s = ra /\ read (memory :> bytes(sig,size)) s = x /\
           read events s = APPEND (trace pc sig src ra) e /\
           memaccess_inbounds (trace pc sig src ra)
              [sig,size;src,size;ea,el;word(pc + got_memcpy),4] [sig,size])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sig,size)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let call = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
      let tr = mk_var("copy",type_of(fst(dest_exists(concl call)))) in
      X_CHOOSE_THEN tr (LABEL_TAC "copy") call THEN
      EXISTS_TAC(at `\pc sig src ra. APPEND
        ((copy:num->int32->int32->int32->int32->(32 address_uarch_event)list) pc sig src (word size) ra)
        [EventJump(word(pc+jump),word(pc + plt_memcpy),T)]`)) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN
    USE_THEN "copy" (MP_TAC o SPECL
      [at `CONS(EventJump(word(pc+jump),word(pc + plt_memcpy),T)) (e:(32 address_uarch_event)list)`;
       `pc:num`;`sig:int32`;`src:int32`;at `word size:int32`;`x:num`;`ra:int32`]) THEN
    ANTS_TAC THENL [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun callee ->
      let callee = REWRITE_RULE[MESON[] `(?d. P d /\ d = v /\ Q d) <=> P v /\ Q v`] callee in
      let _,args = strip_comb(concl callee) in
      MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC(el 1 args) THEN
      CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC;ALL_TAC] THEN CONJ_TAC THENL
       [ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1;2] THEN
        RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 3 THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC(el 2 args) THEN
        CONJ_TAC THENL [ALL_TAC;ACCEPT_TAC callee] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;MEMACCESS_INBOUNDS_APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_NATIVE_PACK_SIG_C_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_pack_sig_c 44 (layout "mldsa44_pack_sig_c") 32);;

let MLDSA_NATIVE_PACK_SIG_C_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_pack_sig_c 65 (layout "mldsa65_pack_sig_c") 48);;

let MLDSA_NATIVE_PACK_SIG_C_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_pack_sig_c 87 (layout "mldsa87_pack_sig_c") 64);;
