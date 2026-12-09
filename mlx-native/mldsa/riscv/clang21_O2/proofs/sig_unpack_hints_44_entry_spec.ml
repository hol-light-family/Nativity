(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_count_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_44_CLEAR_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !row. row<4 ==> !sig h pc sp ra.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mf /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [h,1024;word_sub sp (word 32),32] /\
    ALLPAIRS nonoverlapping [h,1024;word_sub sp (word 32),32]
       [word pc,libmldsa_size;word_add sig (word 2336),84;ea,el]
    ==> ?delta. !e b mc mr saved0 saved1 saved2 saved3 saved4 saved5.
    mld_hints_start 80 b row <= val(b(80+row)) /\ val(b(80+row))<=80
    ==> ensures riscv
      (\s. ALL (\(p,d). bytes_loaded s p d)
                 (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc + mldsa44_sig_unpack_hints) /\ read RA s = ra /\ read SP s = sp /\
           C_ARGUMENTS [h;sig;word row] s /\
           read S0 s = saved0 /\ read S1 s = saved1 /\ read S2 s = saved2 /\
           read S3 s = saved3 /\ read S4 s = saved4 /\ read S5 s = saved5 /\
           (!j. j<84 ==> read(memory :> bytes8(word_add sig (word(2336+j)))) s = b j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+0x6d1c) /\ read SP s = word_sub sp (word 32) /\
           read S0 s = sig /\ read S1 s = word row /\ read S2 s = h /\
           read S3 s = word_zx (b(80+row)) /\ read S4 s = word(mld_hints_start 80 b row) /\
           read S5 s = word_add sig (word 2047) /\
           read(memory :> bytes32(word_sub sp (word 4))) s = ra /\
           read(memory :> bytes32(word_sub sp (word 8))) s = saved0 /\
           read(memory :> bytes32(word_sub sp (word 12))) s = saved1 /\
           read(memory :> bytes32(word_sub sp (word 16))) s = saved2 /\
           read(memory :> bytes32(word_sub sp (word 20))) s = saved3 /\
           read(memory :> bytes32(word_sub sp (word 24))) s = saved4 /\
           read(memory :> bytes32(word_sub sp (word 28))) s = saved5 /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [h,1024;word_sub sp (word 32),32;word_add sig (word 2336),84;ea,el;word(pc + got_memset),4]
             [h,1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5] ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(word_sub sp (word 32),32)])`;;

let MLDSA_SIG_UNPACK_HINTS_44_CLEAR = assume_spec MLDSA_SIG_UNPACK_HINTS_44_CLEAR_STMT;;
