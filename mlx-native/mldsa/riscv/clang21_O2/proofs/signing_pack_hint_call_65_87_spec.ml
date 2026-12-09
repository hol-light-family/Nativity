(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_c_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_sign_wide_pack_call name entry csite hsite ret bytes coff low high tmp pack =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n csite,`csite:num`;n hsite,`hsite:num`;n ret,`ret:num`;
    n bytes,`clen:num`;n coff,`coff:num`;n low,`low:num`;n high,`high:num`;n tmp,`tmp:num`] in
  prove
 (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !sig sp pc.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mc /\
    ALL (nonoverlapping (sig,clen)) [word_add sp (word coff),clen;ea,el;word pc,libmldsa_size] ==>
    ?delta. !e c ms rb. ensures riscv
    (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sig /\
         read(memory :> bytes(word_add sp (word coff),clen)) s=c /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+hsite) /\ read RA s=word(pc+ret) /\
         C_ARGUMENTS [sig;word_add sp (word low);word_add sp (word high);word_add sp (word tmp)] s /\
         read(memory :> bytes(sig,clen)) s=c /\ read events s=APPEND delta e /\
         memaccess_inbounds delta [sig,clen;word_add sp (word coff),clen;ea,el;word(pc + got_memcpy),4] [sig,clen])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sig,clen)])`,
  let exec=MLDSA_SIGNING_EXEC name (entry,ret) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->let th=MATCH_MP (SPEC_ALL pack) h in
    X_CHOOSE_THEN (mk_var("pack",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "pack") th) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`ms:num`;`rb:num`] [] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  RV32_IMAGE_STEPS_TAC exec (1--5) THEN RV32_JALR_STEP_TAC exec (at `word(pc+csite):int32`) 6 THEN
  MLDSA_SIGNING_CALL_TAC exec "pack" [`read events s`;`sig:int32`;at `word_add sp (word coff):int32`;
                                      `c:num`;`pc:num`;`sp:int32`;`read RA s`] 7 THEN
  RV32_IMAGE_STEPS_TAC exec (8--18) THEN RV32_JALR_STEP_TAC exec (at `word(pc+hsite):int32`) 19 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_HINT_CALL  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_call "sign_pack_hint_call_65" 0xedd8 (layout "mldsa65_pack_sig_c")
    (layout "mldsa65_pack_sig_h") 0xee20 48 0x10820 0xc520 0xdd20 0xe020
    MLDSA_NATIVE_PACK_SIG_C_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_HINT_CALL  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_call "sign_pack_hint_call_87" 0x136fc (layout "mldsa87_pack_sig_c")
    (layout "mldsa87_pack_sig_h") 0x13744 64 0x1a120 0x14520 0x16520 0x16920
    MLDSA_NATIVE_PACK_SIG_C_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let mldsa_sign_wide_pack_return name entry status =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(entry+4),`finish:num`;status,`st:(riscvstate,int32)component`] in
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+4) in
  prove(at `!pc e result. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+entry) /\ read A0 s=result /\ read events s=e)
    (\s. read PC s=word(pc+finish) /\ read st s=(result:int32) /\ read events s=e)
    (MAYCHANGE [PC;st])`,
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_RETURN_TO_CLEAR  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_return "sign_pack_return_65" 0xee20 `S7`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_RETURN_TO_CLEAR  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_return "sign_pack_return_87" 0x13744 `S6`);;

(* A z norm failure already has the mu cursor. All later paths execute
   these three instructions before converging on the first wipe. *)
let mldsa_sign_wide_reset_mu name entry off reg =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(entry+12),`next:num`;n off,`off:num`;reg,`reg:(riscvstate,int32)component`] in
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+12) in
  prove(at `!pc sp e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read events s=e)
    (\s. read PC s=word(pc+next) /\ read reg s=word_add sp (word off) /\ read events s=e)
    (MAYCHANGE [PC;A0;reg])`,
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESET_MU  = assuming_proofs (fun () ->
  mldsa_sign_wide_reset_mu "sign_reset_mu_65" 0xee24 0xbca0 `S6`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESET_MU  = assuming_proofs (fun () ->
  mldsa_sign_wide_reset_mu "sign_reset_mu_87" 0x13748 0x13ca0 `S10`);;
