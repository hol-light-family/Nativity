(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_step_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_squeeze32_spec.ml";;

let MLDSA44_CHALLENGE_REFILL_STMT =
 `!pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ nonoverlapping (word_sub sp (word 320),680) (word pc,libmldsa_size)
    ==> ?delta. !e (state:1600 word) cp ms rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc+0x8a68) /\ read SP s = sp /\
          read A0 s = word 136 /\ read S3 s = word 136 /\
          read(memory :> wbytes(word_add sp (word 16))) s = state /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read events s = e)
     (\s. read PC s = word(pc+0x8a58) /\ read A0 s = word 0 /\
          read(memory :> wbytes(word_add sp (word 16))) s = keccak_f1600 state /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s =
            val(keccak_f1600 state) MOD 2 EXP 1088 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 320),320;word_add sp (word 16),204;
             word_add sp (word 224),136;word(pc + rodata_mld_KeccakF_RoundConstants),192]
            [word_sub sp (word 320),320;word_add sp (word 16),204;word_add sp (word 224),136])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_sub sp (word 320),320);memory :> bytes(word_add sp (word 16),204);
        memory :> bytes(word_add sp (word 224),136)])`;;

let MLDSA44_CHALLENGE_REFILL = assume_spec MLDSA44_CHALLENGE_REFILL_STMT;;
