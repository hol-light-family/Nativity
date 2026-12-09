(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_ntt_65_87_spec.ml";;

(* Pending SampleInBall image instances. The fixed local frame is 416
   bytes with at most 16 bytes of realignment and 320 for SHAKE. *)
let rv32_mldsa_sign_sampler_at = new_definition
 `rv32_mldsa_sign_sampler_at entry ret cpoly cbytes tau ctlen pc sp (mc:int32) (mf:int32) (rb:int32) ea el ev C <=>
   ?delta. !e. ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read RA s=word(pc+ret) /\
         C_ARGUMENTS [word_add sp (word cpoly);word_add sp (word cbytes)] s /\
         read(memory :> bytes(word_add sp (word cbytes),ctlen)) s=C /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+ret) /\
         (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word cpoly)) (word(4*i)))) s=mld_poly_challenge tau ctlen C i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [word_add sp (word cpoly),1024;word_add sp (word cbytes),ctlen;word_sub sp (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
          [word_add sp (word cpoly),1024;word_sub sp (word 752),752])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word cpoly),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

(* Pending machine callee at the concrete SampleInBall entry. The sampler
   precondition follows from the public challenge's byte length. *)
let rv32_mldsa_wide_image_challenges = new_definition
 `rv32_mldsa_wide_image_challenges entry ret polyoff coff tau clen mc mf rb ea el ev <=>
   !pc sp C. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
      nonoverlapping (word_add sp (word polyoff),1024) (word_sub sp (word 752),752) /\
      ALLPAIRS nonoverlapping [word_add sp (word polyoff),1024;word_sub sp (word 752),752]
              [word_add sp (word coff),clen;word pc,libmldsa_size;ea,el] /\
      mld_poly_challenge_terminates tau clen C ==> rv32_mldsa_sign_sampler_at entry ret polyoff coff tau clen pc sp mc mf rb ea el ev C`;;

let mldsa_signing_larger_challenge name entry ret cpoly cbytes tau ctlen ntt =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n ret,`ret:num`;n(ret+20),`nextpc:num`;
    n cpoly,`cpoly:num`;n cbytes,`cbytes:num`;n tau,`tau:num`;n ctlen,`ctlen:num`] in
  prove
 (at `!pc sp (mc:int32) (mf:int32) (rb:int32) ea el ev C.
   aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
   ALL (\r. nonoverlapping r (word pc,libmldsa_size)) [word_add sp (word cpoly),1024;word_sub sp (word 752),752] /\
   rv32_mldsa_sign_sampler_at entry ret cpoly cbytes tau ctlen pc sp mc mf rb ea el ev C ==>
   ?delta. !e ct. num_of_bytelist(list_of_seq ct ctlen)=C ==> ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read RA s=word(pc+ret) /\
         C_ARGUMENTS [word_add sp (word cpoly);word_add sp (word cbytes)] s /\
         read(memory :> bytes(word_add sp (word cbytes),ctlen)) s=C /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+nextpc) /\
         (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word cpoly)) (word(4*i)))) s=mld_sign_cphat tau ctlen ct i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [word_add sp (word cpoly),1024;word_add sp (word cbytes),ctlen;word_sub sp (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;
           word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;ea,el]
          [word_add sp (word cpoly),1024;word_sub sp (word 752),752])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word cpoly),1024);memory :> bytes(word_sub sp (word 752),752)])`,
  let exec=MLDSA_SIGNING_EXEC name (ret,ret+4) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;rv32_mldsa_sign_sampler_at] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun h->if is_exists(concl h) then
    X_CHOOSE_THEN `sample:(32 address_uarch_event)list` (LABEL_TAC "sample") h else ASSUME_TAC h)) THEN
  MP_TAC(SPECL[`sp:int32`;`pc:num`] ntt) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ntt:(32 address_uarch_event)list` (LABEL_TAC "ntt")) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] [] THEN
  REMOVE_THEN "sample" (MP_TAC o SPEC `e:(32 address_uarch_event)list`) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  REMOVE_THEN "ntt" (MP_TAC o SPECL[`read events s1`;`ct:num->byte`;`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`]) THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub sp (word 48):int32=word_add (word_sub sp (word 752)) (word 704)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_CALL_TO_Z  = assuming_proofs (fun () ->
  mldsa_signing_larger_challenge "sign_challenge_call_65" (layout "mldsa65_poly_challenge")
    0xeb68 0xc120 0x10820 49 48
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_RETURN_TO_Z);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_CALL_TO_Z  = assuming_proofs (fun () ->
  mldsa_signing_larger_challenge "sign_challenge_call_87" (layout "mldsa87_poly_challenge")
    0x1348c 0x14120 0x1a120 60 64
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_RETURN_TO_Z);;
