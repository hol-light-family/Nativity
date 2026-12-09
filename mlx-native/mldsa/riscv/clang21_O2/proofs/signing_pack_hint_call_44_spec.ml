(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_c_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !sig sp pc.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mc /\
    ALL (nonoverlapping (sig,32)) [word_add sp (word 0xac20),32;ea,el;word pc,libmldsa_size] ==>
    ?delta. !e c ms rb. ensures riscv
    (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
         read PC s=word(pc+0xa8a0) /\ read SP s=sp /\ read S1 s=sig /\
         read(memory :> bytes(word_add sp (word 0xac20),32)) s=c /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc + mldsa44_pack_sig_h) /\ read RA s=word(pc+0xa8e8) /\
         C_ARGUMENTS [sig;word_add sp (word 0x7920);word_add sp (word 0x8920);word_add sp (word 0x8c20)] s /\
         read(memory :> bytes(sig,32)) s=c /\ read events s=APPEND delta e /\
         memaccess_inbounds delta [sig,32;word_add sp (word 0xac20),32;ea,el;word(pc + got_memcpy),4] [sig,32])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(sig,32)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_HINT_CALL_STMT;;

(* An r0/ct0 rejection enters at a8f0; the packing return at a8e8
   carries its actual status. Both restore the three loop pointers. *)
let mldsa_sign44_before_clear reject =
  let entry=if reject then 0xa8f0 else 0xa8e8 in
  let at=vsubst[mk_small_numeral entry,`entry:num`;(if reject then `T` else `F`),`reject:bool`] in
  let exec=MLDSA_SIGNING_EXEC (if reject then "sign_reject_reset" else "sign_pack_reset") (entry,0xa918) in
  prove(at `!pc sp. ?delta. !e code. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ (~reject ==> read A0 s=code) /\ read events s=e)
    (\s. read PC s=word(pc+0xa918) /\ read S10 s=(if reject then word 0xffffffff else code) /\
         read S3 s=word_add sp (word 0x70a0) /\ read S4 s=word_add sp (word 0x70e0) /\ read S11 s=word_add sp (word 0x2420) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta [] [])
    (MAYCHANGE [PC;A0;S3;S4;S10;S11] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--(if reject then 10 else 11)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NORM_REJECT_TO_CLEAR  = assuming_proofs (fun () ->
  mldsa_sign44_before_clear true);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_PACK_RETURN_TO_CLEAR  = assuming_proofs (fun () ->
  mldsa_sign44_before_clear false);;
