(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_44_spec.ml";;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !r a y tmp pc stackpointer ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 4 mc /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 r /\ aligned 4 a /\ aligned 4 tmp /\
      PAIRWISE nonoverlapping [r,4096;tmp,4096;word_sub stackpointer (word 96),96] /\
      ALLPAIRS nonoverlapping [r,4096;tmp,4096;word_sub stackpointer (word 96),96]
                              [word pc,libmldsa_size;ea,el;a,16384;y,4096] ==>
      ?delta. !e A Y ms rb. ensures riscv
        (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
             read PC s = word(pc + mldsa44_polyvec_matrix_pointwise_montgomery_yvec_eager) /\ read RA s=ra /\ read SP s=stackpointer /\ C_ARGUMENTS [r;a;y;tmp] s /\
             (!i. i<4096 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = A i) /\
             (!i. i<1024 ==> read(memory :> bytes32(word_add y (word(4*i)))) s = Y i) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s=e)
        (\s. read PC s=ra /\
             (!i. i<1024 ==> read(memory :> bytes32(word_add r (word(4*i)))) s =
                mld_polyvec_map mld_poly_invntt_tomont
                  (mld_polyvec_matrix_pointwise_montgomery 4 A (mld_polyvec_map mld_poly_ntt Y)) i) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [r,4096;tmp,4096;word_sub stackpointer (word 96),96;a,16384;y,4096;
                                       word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                                      [r,4096;tmp,4096;word_sub stackpointer (word 96),96])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(r,4096);memory :> bytes(tmp,4096);memory :> bytes(word_sub stackpointer (word 96),96)])`;;

let MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
