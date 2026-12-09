(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

(* At b270 the verifier has already computed tr = SHAKE256(pk,64).
   Its next call hashes tr, the prefix and the message, then wipes tr. *)
let MLDSA_VERIFY_INTERNAL_44_HASH_MU_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp prefix n message m (cp:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ n<2 EXP 32 /\ m<2 EXP 32 /\
    ALLPAIRS nonoverlapping [word_sub sp (word 576),576]
                            [word_add sp (word 0x4820),64;prefix,n;message,m;word_add sp (word 0x5c60),64] /\
    ALLPAIRS nonoverlapping [word_add sp (word 0x5c60),64; word_add sp (word 0x4820),64;word_sub sp (word 576),576]
                            [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e tr p msg.
       LENGTH tr=64 /\ LENGTH p=n /\ LENGTH msg=m ==>
       ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+0xb270) /\ read SP s = sp /\ read S7 s = prefix /\ read S6 s = word n /\
             read S4 s = message /\ read S5 s = word m /\
             read(memory :> bytes(word_add sp (word 0x4820),64)) s = num_of_bytelist tr /\
             read(memory :> bytes(prefix,n)) s = num_of_bytelist p /\
             read(memory :> bytes(message,m)) s = num_of_bytelist msg /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+0xb2c4) /\
             read(memory :> bytes(word_add sp (word 0x5c60),64)) s =
               num_of_bytelist(mldsa_h (APPEND tr (APPEND p msg)) 64) /\
             read(memory :> bytes(word_add sp (word 0x4820),64)) s = 0 /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta
               [word_add sp (word 0x5c60),64;word_add sp (word 0x4820),64;prefix,n;message,m;
                word_sub sp (word 576),576;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
               [word_add sp (word 0x5c60),64;word_add sp (word 0x4820),64;word_sub sp (word 576),576])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(word_add sp (word 0x5c60),64);memory :> bytes(word_add sp (word 0x4820),64);
                    memory :> bytes(word_sub sp (word 576),576)])`;;

let MLDSA_VERIFY_INTERNAL_44_HASH_MU = assume_spec MLDSA_VERIFY_INTERNAL_44_HASH_MU_STMT;;
