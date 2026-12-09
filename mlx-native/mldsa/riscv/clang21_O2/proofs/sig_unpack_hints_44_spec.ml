(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_entry_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_scan_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_padding_spec.ml";;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !h sig pc sp ra row (b:num->byte).
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 h /\
    aligned 4 mf /\ aligned 4 ra /\ row<4 /\
    PAIRWISE nonoverlapping [h,1024;word_sub sp (word 32),32] /\
    ALLPAIRS nonoverlapping [h,1024;word_sub sp (word 32),32]
       [word pc,libmldsa_size;word_add sig (word 2336),84;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(p,d). bytes_loaded s p d)
                 (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc + mldsa44_sig_unpack_hints) /\ read RA s = ra /\ read SP s = sp /\
           C_ARGUMENTS [h;sig;word row] s /\
           (!j. j<84 ==> read(memory :> bytes8(word_add sig (word(2336+j)))) s = b j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s = mld_unpack_hints_ret 80 4 b row /\
           (C_RETURN s = word 0 ==> !i. i<256 ==>
             read(memory :> bytes32(word_add h (word(4*i)))) s = mld_unpack_hints 80 b row i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [h,1024;word_sub sp (word 32),32;word_add sig (word 2336),84;ea,el;word(pc + got_memset),4]
             [h,1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(word_sub sp (word 32),32)])`;;

let MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_SIG_UNPACK_HINTS_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
