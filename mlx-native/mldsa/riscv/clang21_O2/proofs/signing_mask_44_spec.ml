(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_44_spec.ml";;

(* At each reached attempt the low sixteen bits of 4*n are the base
   nonce. The bound leaves all four lane nonces in range. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXPAND_MASK_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     ALLPAIRS nonoverlapping [word_sub sp (word 4464),4464;word_add sp (word 0x9c20),4096] [word pc,libmldsa_size;ea,el]
   ==> ?delta. !e n seed rb. n<mld_max_signing_attempts 4 ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
            read PC s = word(pc+0xa238) /\ read SP s = sp /\ read S5 s = word n /\ read S4 s = word_add sp (word 0x70e0) /\
            read(memory :> bytes(word_add sp (word 0x70e0),64)) s = seed /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+0xa258) /\
            (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x9c20)) (word(4*i)))) s =
                            mld_sign_y mld_poly_uniform_gamma1_17 seed (4*n) i) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_sub sp (word 4464),4464;word_add sp (word 0x70e0),64;word_add sp (word 0x9c20),4096;
                word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
               [word_sub sp (word 4464),4464;word_add sp (word 0x9c20),4096])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 4464),4464);memory :> bytes(word_add sp (word 0x9c20),4096)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXPAND_MASK = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXPAND_MASK_STMT;;
