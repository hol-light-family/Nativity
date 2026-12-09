(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp challenge (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [word_sub sp (word 752),752;word_add sp (word 0x4820),1024]
                             [word pc,libmldsa_size;ea,el] /\
    mld_poly_challenge_terminates 39 32 challenge
    ==> ?delta. !e.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0xb2ec) /\ read SP s = sp /\
          read(memory :> bytes(word_add sp (word 0x5c40),32)) s = challenge /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb30c) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4820)) (word(4*i)))) s =
                        mld_poly_challenge 39 32 challenge i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word 0x4820),1024;word_add sp (word 0x5c40),32;word_sub sp (word 752),752;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x4820),1024;word_sub sp (word 752),752])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x4820),1024);memory :> bytes(word_sub sp (word 752),752)])`;;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE = assume_spec MLDSA_VERIFY_INTERNAL_44_CHALLENGE_STMT;;
