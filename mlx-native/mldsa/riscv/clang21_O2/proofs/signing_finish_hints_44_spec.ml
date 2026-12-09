(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_call_44_spec.ml";;

(* Only the all-norms-passed branch reaches this code. Its hint inputs
   are the two arrays released by mld_sign_attempt_declass. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !pc sp sig x B. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      PAIRWISE nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] /\
      ALLPAIRS nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] [word pc,libmldsa_size;ea,el] ==>
   ?delta. !e c rb. ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) rb) /\
         read PC s=word(pc+0xa8a0) /\ read SP s=sp /\ read S1 s=sig /\
         read(memory :> bytes(word_add sp (word 0xac20),32)) s=c /\
         (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7920)) (word(4*i)))) s=x i) /\
         (!j. j<768 ==> read(memory :> bytes8(word_add (word_add sp (word 0x8920)) (word j))) s=B j) /\
         read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+0xa918) /\ read S10 s=mld_pack_hints_ret 80 4 (mld_polyvec_make_hint_88 x B) /\
         read S3 s=word_add sp (word 0x70a0) /\ read S4 s=word_add sp (word 0x70e0) /\ read S11 s=word_add sp (word 0x2420) /\
         read(memory :> bytes(sig,32)) s=c /\
         (mld_hint_count (mld_polyvec_make_hint_88 x B) 1024<=80 ==>
          !j. j<84 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word j))) s=
                       mld_pack_hints 80 4 (mld_polyvec_make_hint_88 x B) j) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [sig,2420;sp,0xac40;word_sub sp (word 48),48;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
          [sig,2420;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S10;S11] ,,
     MAYCHANGE [memory :> bytes(sig,32);memory :> bytes(word_add sig (word 2336),84);
                memory :> bytes(word_add sp (word 0x8c20),1024);memory :> bytes(word_sub sp (word 48),48)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS_STMT;;
