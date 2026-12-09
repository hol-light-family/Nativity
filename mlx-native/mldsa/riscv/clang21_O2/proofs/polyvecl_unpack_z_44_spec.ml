(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/polyvecl_unpack_z_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "lib/mlkem_native_image.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

let MLDSA44_POLYZ_UNPACK_SEGMENT_CODE =
  let entry = rv32im_mldsa_multilevel_O2_mldsa44_polyz_unpack_offset in
  RISCV_SEGMENT_CODE_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa44_polyz_unpack_mc
    (entry,entry+rv32im_mldsa_multilevel_O2_mldsa44_polyz_unpack_size);;

let MLDSA44_POLYVECL_UNPACK_Z_FULL_STMT =
 `!pc d a sp ra. aligned 4096 (word pc:int32) /\ aligned 16 sp /\ aligned 4 d /\ aligned 4 ra /\
     nonoverlapping (d,4096) (word_sub sp (word 16),16) /\
     ALLPAIRS nonoverlapping [d,4096;word_sub sp (word 16),16] [a,2304;word pc,libmldsa_size]
     ==> ?delta. !e x mc mf mr.
       ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
             read PC s = word(pc + mldsa44_polyvecl_unpack_z) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [d;a] s /\
             (!j. j<2304 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
        (\s. read PC s = ra /\
             (!j. j<1024 ==> read(memory :> bytes32(word_add d (word(4*j)))) s =
                           mld_polyvec_unpack 576 mld_polyz_unpack_17 x j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [a,2304;d,4096;word_sub sp (word 16),16]
                                      [d,4096;word_sub sp (word 16),16])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(d,4096);memory :> bytes(word_sub sp (word 16),16)])`;;

let MLDSA44_POLYVECL_UNPACK_Z_FULL = assume_spec MLDSA44_POLYVECL_UNPACK_Z_FULL_STMT;;
