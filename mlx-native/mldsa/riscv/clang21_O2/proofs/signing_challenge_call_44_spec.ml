(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_ntt_44_spec.ml";;

(* The signing call to poly_challenge_44 at 0x89a4 fixes all
   call operands, including the return address and the 752-byte budget.
   C is exactly the challenge released in mld_sign_attempt_declass. *)
let rv32_mldsa44_sign_challenge = new_definition
 `rv32_mldsa44_sign_challenge pc sp (mc:int32) (mf:int32) (rb:int32) ea el ev C <=>
   ?delta. !e. ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
         read PC s=word(pc + mldsa44_poly_challenge) /\ read SP s=sp /\ read RA s=word(pc+0xa3ac) /\
         C_ARGUMENTS [word_add sp (word 0x7520);word_add sp (word 0xac20)] s /\
         read(memory :> bytes(word_add sp (word 0xac20),32)) s=C /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+0xa3ac) /\
         (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*i)))) s=mld_poly_challenge 39 32 C i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [word_add sp (word 0x7520),1024;word_add sp (word 0xac20),32;word_sub sp (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
          [word_add sp (word 0x7520),1024;word_sub sp (word 752),752])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x7520),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CHALLENGE_CALL_TO_Z_STMT =
 `!pc sp (mc:int32) (mf:int32) (rb:int32) ea el ev C.
   aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
   ALL (\r. nonoverlapping r (word pc,libmldsa_size)) [word_add sp (word 0x7520),1024;word_sub sp (word 752),752] /\
   rv32_mldsa44_sign_challenge pc sp mc mf rb ea el ev C ==>
   ?delta. !e ct. num_of_bytelist(list_of_seq ct 32)=C ==> ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
         read PC s=word(pc + mldsa44_poly_challenge) /\ read SP s=sp /\ read RA s=word(pc+0xa3ac) /\
         C_ARGUMENTS [word_add sp (word 0x7520);word_add sp (word 0xac20)] s /\
         read(memory :> bytes(word_add sp (word 0xac20),32)) s=C /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+0xa3c0) /\
         (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*i)))) s=mld_sign_cphat 39 32 ct i) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [word_add sp (word 0x7520),1024;word_add sp (word 0xac20),32;word_sub sp (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;
           word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;ea,el]
          [word_add sp (word 0x7520),1024;word_sub sp (word 752),752])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x7520),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CHALLENGE_CALL_TO_Z = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CHALLENGE_CALL_TO_Z_STMT;;
