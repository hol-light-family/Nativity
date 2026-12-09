(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_pointwise_row_44_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW_DOT_STMT =
 `!pc sp row. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ row<4 /\
    nonoverlapping (word_add sp (word 0x420),1024) (word pc,libmldsa_size)
    ==> ?delta. !e matrix z mc ms rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
          read PC s = word(pc+0xb334) /\ read SP s = sp /\ read S4 s = word row /\
          (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s = matrix i) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s = z i) /\
          read events s = e)
     (\s. read PC s = word(pc+0xb358) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*i)))) s =
                 mld_polyvec_matrix_pointwise_montgomery 4 matrix z (256*row+i)) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sp (word 0x820),16384;word_add sp (word 0x4c20),4096;
                                   word_add sp (word 0x420),1024] [word_add sp (word 0x420),1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x420),1024)])`;;

let MLDSA_VERIFY_INTERNAL_44_ROW_DOT = assume_spec MLDSA_VERIFY_INTERNAL_44_ROW_DOT_STMT;;
