(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_pk_hash_spec.ml";;

(* When ext = 0, hash the public key and then hash its 64-byte digest
   followed by the prefix and message. The prefix or message may be empty. *)
let MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk prefix n message m (cp:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ n<2 EXP 32 /\ m<2 EXP 32 /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 0x820),208;word_add sp (word 0x4820),64;
       word_add sp (word 0x5c60),64;word_sub sp (word 576),576]
      [pk,1312;prefix,n;message,m;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e pubkey p msg. LENGTH pubkey=1312 /\ LENGTH p=n /\ LENGTH msg=m ==>
     ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mldsa_multilevel_O2_image pc (val cp) (val mf) (val rb)) /\
           read PC s = word(pc+0xb1b8) /\ read SP s = sp /\ read S8 s = word 0 /\ read S1 s = pk /\
           read S7 s = prefix /\ read S6 s = word n /\ read S4 s = message /\ read S5 s = word m /\
           read(memory :> bytes(pk,1312)) s = num_of_bytelist pubkey /\
           read(memory :> bytes(prefix,n)) s = num_of_bytelist p /\
           read(memory :> bytes(message,m)) s = num_of_bytelist msg /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+0xb2c4) /\
           read(memory :> bytes(word_add sp (word 0x5c60),64)) s =
             num_of_bytelist(mldsa_h (APPEND (mldsa_h pubkey 64) (APPEND p msg)) 64) /\
           read(memory :> bytes(word_add sp (word 0x4820),64)) s = 0 /\
           read(memory :> bytes(word_add sp (word 0x820),208)) s = 0 /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [pk,1312;prefix,n;message,m;word_add sp (word 0x820),208;
             word_add sp (word 0x4820),64;word_add sp (word 0x5c60),64;word_sub sp (word 576),576;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x820),208;word_add sp (word 0x4820),64;
             word_add sp (word 0x5c60),64;word_sub sp (word 576),576])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S8;S10] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x820),208);memory :> bytes(word_add sp (word 0x4820),64);
                  memory :> bytes(word_add sp (word 0x5c60),64);memory :> bytes(word_sub sp (word 576),576)])`;;

let MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU = assume_spec MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU_STMT;;
