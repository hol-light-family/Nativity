(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_MATRIX_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev
    ==> !pc sp pk rho.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\ mld_matrix_terminates 4 4 rho /\
    nonoverlapping (word_sub sp (word 5072),5072) (pk,32) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 0x820),16384]
                             [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e (mr:int32).
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val mr)) /\
          read PC s = word(pc+0xb2d8) /\ read SP s = sp /\ read S1 s = pk /\
          read(memory :> bytes(pk,32)) s = rho /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb2ec) /\
          (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                          mld_polyvec_matrix_expand 4 rho i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [pk,32;word_sub sp (word 5072),5072;word(pc + rodata_mld_KeccakF_RoundConstants),192;
             word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [word_add sp (word 0x820),16384;word_sub sp (word 5072),5072])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_add sp (word 0x820),16384);
        memory :> bytes(word_sub sp (word 5072),5072)])`;;

let MLDSA_VERIFY_INTERNAL_44_MATRIX = assume_spec MLDSA_VERIFY_INTERNAL_44_MATRIX_STMT;;
