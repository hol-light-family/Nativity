(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "lib/mlkem_native_image.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

let rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_unpack_z_mc =
  define_word_list "rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_unpack_z_mc"
    (term_of_bytes (Bytes.of_string "\x13\x01\x01\xff\x23\x26\x11\x00\x23\x24\x81\x00\x23\x22\x91\x00\
    \x23\x20\x21\x01\x13\x84\x05\x00\x93\x04\x05\x00\x97\xf0\xff\xff\
    \xe7\x80\x00\x22\x13\x85\x04\x40\x93\x05\x04\x28\x97\xf0\xff\xff\
    \xe7\x80\x00\x21\x13\x89\xf4\x7f\x13\x05\x19\x00\x93\x05\x04\x50\
    \x97\xf0\xff\xff\xe7\x80\xc0\x1f\x13\x05\x19\x40\x93\x05\x04\x78\
    \x97\xf0\xff\xff\xe7\x80\xc0\x1e\x37\x15\x00\x00\x13\x04\xf4\x7f\
    \x33\x85\xa4\x00\x93\x05\x14\x20\x97\xf0\xff\xff\xe7\x80\x40\x1d\
    \x13\x05\x50\x00\x13\x15\xa5\x00\x33\x85\xa4\x00\x93\x05\x14\x48\
    \x97\xf0\xff\xff\xe7\x80\xc0\x1b\x13\x05\x30\x00\x13\x15\xb5\x00\
    \x33\x85\xa4\x00\x93\x05\x14\x70\x83\x20\xc1\x00\x03\x24\x81\x00\
    \x83\x24\x41\x00\x03\x29\x01\x00\x13\x01\x01\x01\x17\xf3\xff\xff\
    \x67\x00\x03\x19"));;

let MLDSA_NATIVE_POLYVECL_UNPACK_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!pc d a sp ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 d /\ aligned 4 ra /\
     nonoverlapping (d,7168) (word_sub sp (word 16),16) /\
     ALLPAIRS nonoverlapping [d,7168;word_sub sp (word 16),16] [a,4480;word pc,libmldsa_size]
     ==> ?delta. !e x mc mf mr.
       ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
             read PC s = word(pc + mldsa87_polyvecl_unpack_z) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [d;a] s /\
             (!j. j<4480 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
        (\s. read PC s = ra /\
             (!j. j<1792 ==> read(memory :> bytes32(word_add d (word(4*j)))) s =
                           mld_polyvec_unpack 640 mld_polyz_unpack_19 x j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [a,4480;d,7168;word_sub sp (word 16),16]
                                      [d,7168;word_sub sp (word 16),16])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(d,7168);memory :> bytes(word_sub sp (word 16),16)])`;;

let MLDSA_NATIVE_POLYVECL_UNPACK_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_UNPACK_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
