(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_mu_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_HASH_PK_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_add sp (word 0x820),208;word_add sp (word 0x4820),64;
                               word_sub sp (word 320),320]
                              [pk,1312;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e pubkey cp rb. LENGTH pubkey=1312 ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
          read PC s = word(pc+0xb1b8) /\ read SP s = sp /\ read S1 s = pk /\ read S8 s = word 0 /\
          read(memory :> bytes(pk,1312)) s = num_of_bytelist pubkey /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb270) /\
          read(memory :> bytes(word_add sp (word 0x4820),64)) s = num_of_bytelist(mldsa_h pubkey 64) /\
          read(memory :> bytes(word_add sp (word 0x820),208)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [pk,1312;word_add sp (word 0x820),208;word_add sp (word 0x4820),64;
             word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x820),208;word_add sp (word 0x4820),64;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S8;S10] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x820),208);memory :> bytes(word_add sp (word 0x4820),64);
                 memory :> bytes(word_sub sp (word 320),320)])`;;

let MLDSA_VERIFY_INTERNAL_44_HASH_PK = assume_spec MLDSA_VERIFY_INTERNAL_44_HASH_PK_STMT;;
