(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_shake_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_unpack_z_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

let MLDSA_SIGNING_GAMMA1_READ_BLOCKS_STMT =
 `!s:riscvstate a M. read(memory :> bytes(a,680)) s =
      mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5 ==>
      !j. j<576 ==> read(memory :> bytes8(word_add a (word j))) s = mld_shake256_stream 66 M j`;;

let MLDSA_SIGNING_GAMMA1_READ_BLOCKS = assume_spec MLDSA_SIGNING_GAMMA1_READ_BLOCKS_STMT;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK_STMT =
 `!pc sp d. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    (!j. j<4 ==> aligned 4 (d j)) /\ PAIRWISE nonoverlapping [d 0,1024;d 1,1024;d 2,1024;d 3,1024] /\
    ALLPAIRS nonoverlapping [d 0,1024;d 1,1024;d 2,1024;d 3,1024] [sp,4096;word pc,libmldsa_size] ==>
    ?delta. !e cp ms rb seed (nonce:num->int16).
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+0x87f4) /\ read SP s = sp /\
            read S4 s = d 0 /\ read S3 s = d 1 /\ read S2 s = d 2 /\ read(memory :> bytes32(word_add sp (word 28))) s = d 3 /\
            read S5 s = word_add sp (word 0x780) /\ read S6 s = word_add sp (word 0xa40) /\ read S7 s = word_add sp (word 0xd00) /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+704*j)),680)) s =
                mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 (seed+2 EXP 512*val(nonce j))) 5) /\
            read events s = e)
       (\s. read PC s = word(pc+0x8834) /\
            (!j. j<4 ==> !i. i<256 ==> read(memory :> bytes32(word_add (d j) (word(4*i)))) s =
                              mld_poly_uniform_gamma1_17 seed (nonce j) i) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_add sp (word 28),4;word_add sp (word 1216),2816;d 0,1024;d 1,1024;d 2,1024;d 3,1024]
                                     [d 0,1024;d 1,1024;d 2,1024;d 3,1024])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(d 0,1024);memory :> bytes(d 1,1024);memory :> bytes(d 2,1024);memory :> bytes(d 3,1024)])`;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK = assume_spec MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK_STMT;;
