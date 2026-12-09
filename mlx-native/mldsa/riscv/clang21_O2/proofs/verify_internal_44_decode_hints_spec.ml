(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp sig row b.
    aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 mf /\ row<4 /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 32),1024;word_sub sp (word 32),32]
      [word pc,libmldsa_size;word_add sig (word 2336),84;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,d). bytes_loaded s a d) (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
           read PC s = word(pc+0xb3d0) /\ read SP s = sp /\ read S2 s = sig /\ read S4 s = word row /\
           (!i. i<84 ==> read(memory :> bytes8(word_add sig (word(2336+i)))) s = b i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let rc = mld_unpack_hints_ret 80 4 b row in
           read PC s = word(pc+(if rc=word 0 then 0xb3e8 else 0xb55c)) /\
           (rc=word 0 ==> !i. i<256 ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s =
                                           mld_unpack_hints 80 b row i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add sp (word 32),1024;word_sub sp (word 32),32;word_add sig (word 2336),84;ea,el;
              word(pc + got_memset),4]
             [word_add sp (word 32),1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 32),1024);memory :> bytes(word_sub sp (word 32),32)])`;;

let MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS = assume_spec MLDSA_VERIFY_INTERNAL_44_DECODE_HINTS_STMT;;
