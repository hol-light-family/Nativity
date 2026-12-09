(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_refill_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

let MLDSA44_CHALLENGE_FIRST_BLOCK_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp seed (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALL (nonoverlapping (word_sub sp (word 320),680)) [seed,32;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e challenge.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0x89e0) /\ read SP s = sp /\ read S2 s = seed /\
          read(memory :> bytes(seed,32)) s = challenge /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x8a28) /\ read S2 s = word_add sp (word 224) /\ read S3 s = word 136 /\
          read(memory :> wbytes(word_add sp (word 16))) s = keccak_f1600(mld_shake256_state 32 challenge) /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s =
            num_of_bytelist(list_of_seq (mld_shake256_byte 32 challenge) 136) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [seed,32;word_sub sp (word 320),320;word_sub sp (word 16),16;sp,0;
             word_add sp (word 16),204;word_add sp (word 224),136;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_sub sp (word 320),320;word_sub sp (word 16),16;sp,0;
             word_add sp (word 16),204;word_add sp (word 224),136])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 320),320);
                 memory :> bytes(word_sub sp (word 16),16);memory :> bytes(sp,0);
                 memory :> bytes(word_add sp (word 16),204);memory :> bytes(word_add sp (word 224),136)])`;;

let MLDSA44_CHALLENGE_FIRST_BLOCK = assume_spec MLDSA44_CHALLENGE_FIRST_BLOCK_STMT;;
