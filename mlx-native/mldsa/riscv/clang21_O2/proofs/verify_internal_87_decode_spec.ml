(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_unpack_z_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_norm_spec.ml";;

(* The first 64 signature bytes hold ctilde. Decode the following
   4480 bytes into the verifier's stack before testing Z. *)
let MLDSA_VERIFY_INTERNAL_87_DECODE_Z_STMT =
 `!pc sp sig bad. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\
    nonoverlapping (word_sub sp (word 32),32) (word_add sp (word 0xec20),7168) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 32),32;word_add sp (word 0xec20),7168]
                            [word_add sig (word 64),4480;word pc,libmldsa_size]
    ==> ?delta. !e packed mc mf mr.
    (bad <=> ~(mld_polyvec_chknorm 7 (mld_polyvec_unpack 640 mld_polyz_unpack_19 packed) (word 524168) = word 0))
    ==> ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+0x13e74) /\ read SP s = sp /\ read S3 s = sig /\
          (!j. j<4480 ==> read(memory :> bytes8(word_add (word_add sig (word 64)) (word j))) s = packed j) /\
          read events s = e)
     (\s. read PC s = word(if bad then pc+0x14254 else pc+0x13eb0) /\ read S1 s = word 0xfffffffa /\
          (!j. j<1792 ==> read(memory :> bytes32(word_add (word_add sp (word 0xec20)) (word(4*j)))) s =
                         mld_polyvec_unpack 640 mld_polyz_unpack_19 packed j) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word 64),4480;word_add sp (word 0xec20),7168;word_sub sp (word 16),16;word_sub sp (word 32),32]
                                   [word_add sp (word 0xec20),7168;word_sub sp (word 16),16;word_sub sp (word 32),32])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0xec20),7168);memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_sub sp (word 32),32)])`;;

let MLDSA_VERIFY_INTERNAL_87_DECODE_Z = assume_spec MLDSA_VERIFY_INTERNAL_87_DECODE_Z_STMT;;
