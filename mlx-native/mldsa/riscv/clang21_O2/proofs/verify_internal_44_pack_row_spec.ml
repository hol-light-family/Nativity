(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_88_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_PACK_ROW_STMT =
 `!pc sp d (x:num->int32) (y:num->int32) row.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ row<4 /\
    ALLPAIRS nonoverlapping [word_add sp (word 0x420),1024;d,192]
      [word pc,libmldsa_size;word_add sp (word 32),1024] /\
    nonoverlapping (d,192) (word_add sp (word 0x420),1024)
    ==> ?delta. !e mc mf mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
           read PC s = word(pc+0xb3e8) /\ read SP s = sp /\ read S4 s = word row /\
           read S5 s = d /\ read S6 s = word 4 /\ read events s = e /\
           (!i. i<256 ==> read(memory :> bytes32(word_add sp (word(0x420+4*i)))) s = x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s = y i))
      (\s. read PC s = word(pc+(if row+1=4 then 0xb414 else 0xb334)) /\
           read S4 s = word(row+1) /\ read S5 s = word_add d (word 192) /\
           (!i. i<192 ==> read(memory :> bytes8(word_add d (word i))) s =
             mld_polyw1_pack_88 (mld_poly_use_hint_88 x y) i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sp (word 0x420),1024;word_add sp (word 32),1024;d,192]
                                     [word_add sp (word 0x420),1024;d,192])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x420),1024);memory :> bytes(d,192)])`;;

let MLDSA_VERIFY_INTERNAL_44_PACK_ROW = assume_spec MLDSA_VERIFY_INTERNAL_44_PACK_ROW_STMT;;
