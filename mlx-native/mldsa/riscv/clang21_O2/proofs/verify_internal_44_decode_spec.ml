(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_unpack_z_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_norm_spec.ml";;

(* The first 32 signature bytes hold ctilde. Decode the following
   2304 bytes into the verifier's stack before testing Z. *)
let MLDSA_VERIFY_INTERNAL_44_DECODE_Z_STMT =
 `!pc sp sig bad. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\
    ALLPAIRS nonoverlapping [word_sub sp (word 16),16;word_add sp (word 0x4c20),4096]
                            [word_add sig (word 32),2304;word pc,libmldsa_size]
    ==> ?delta. !e packed mc mf mr.
    (bad <=> ~(mld_polyvec_chknorm 4 (mld_polyvec_unpack 576 mld_polyz_unpack_17 packed) (word 130994) = word 0))
    ==> ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+0xb17c) /\ read SP s = sp /\ read S2 s = sig /\
          (!j. j<2304 ==> read(memory :> bytes8(word_add (word_add sig (word 32)) (word j))) s = packed j) /\
          read events s = e)
     (\s. read PC s = word(if bad then pc+0xb55c else pc+0xb1b8) /\ read S3 s = word 0xfffffffa /\
          (!j. j<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*j)))) s =
                         mld_polyvec_unpack 576 mld_polyz_unpack_17 packed j) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word 32),2304;word_add sp (word 0x4c20),4096;word_sub sp (word 16),16]
                                   [word_add sp (word 0x4c20),4096;word_sub sp (word 16),16])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x4c20),4096);memory :> bytes(word_sub sp (word 16),16)])`;;

let MLDSA_VERIFY_INTERNAL_44_DECODE_Z = assume_spec MLDSA_VERIFY_INTERNAL_44_DECODE_Z_STMT;;
