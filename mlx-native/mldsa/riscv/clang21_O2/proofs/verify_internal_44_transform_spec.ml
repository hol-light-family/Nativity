(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let MLDSA_VERIFY_INTERNAL_44_Z_NTT_STMT =
 `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    ALL (\r. nonoverlapping r (word pc,libmldsa_size))
        [word_add sp (word 0x4c20),4096;word_sub sp (word 64),64]
    ==> ?delta. !e x cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+0xb2c4) /\ read SP s = sp /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+0xb2d8) /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s =
                        mld_polyvec_map mld_poly_ntt x i) /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add sp (word 0x4c20),4096;word_sub sp (word 64),64;word(pc + rodata_mld_zetas),1024]
             [word_add sp (word 0x4c20),4096;word_sub sp (word 64),64])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x4c20),4096);memory :> bytes(word_sub sp (word 64),64)])`;;

let MLDSA_VERIFY_INTERNAL_44_Z_NTT = assume_spec MLDSA_VERIFY_INTERNAL_44_Z_NTT_STMT;;

let MLDSA_VERIFY_INTERNAL_44_ROW_INIT_STMT =
 `!pc sp e. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0xb320) /\ read SP s = sp /\ read events s = e)
      (\s. read PC s = word(pc+0xb334) /\ read S4 s = word 0 /\
           read S5 s = word_add sp (word 0x5ca0) /\ read S6 s = word 4 /\
           read events s = e)
      (MAYCHANGE [PC;A0;S4;S5;S6])`;;

let MLDSA_VERIFY_INTERNAL_44_ROW_INIT = assume_spec MLDSA_VERIFY_INTERNAL_44_ROW_INIT_STMT;;
