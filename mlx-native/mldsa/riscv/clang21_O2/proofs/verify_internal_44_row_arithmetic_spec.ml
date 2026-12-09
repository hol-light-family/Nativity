(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/unpack_pk_t1_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_shiftl_image_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_pointwise_montgomery_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_caddq_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC_STMT =
 `!pc sp pk row. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ row<4 /\
    ALL (\r. nonoverlapping r (word pc,libmldsa_size))
      [word_sub sp (word 48),48;word_add sp (word 0x20),1024;word_add sp (word 0x420),1024] /\
    nonoverlapping (word_add sp (word 0x20),1024) (word_add pk (word(32+320*row)),320)
    ==> ?delta. !e key dot cphat cp ms rb.
    ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+0xb358) /\ read SP s = sp /\ read S1 s = pk /\ read S4 s = word row /\
           (!j. j<320 ==> read(memory :> bytes8(word_add (word_add pk (word(32+320*row))) (word j))) s =
                          key(32+320*row+j)) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*j)))) s = dot j) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4820)) (word(4*j)))) s = cphat j) /\
           read events s = e)
      (\s. read PC s = word(pc+0xb3d0) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*j)))) s =
             mld_poly_caddq (mld_poly_invntt_tomont (mld_poly_reduce
               (mld_poly_sub dot (mld_poly_pointwise_montgomery
                 (mld_poly_ntt (mld_poly_shiftl (mld_polyt1_unpack (\k. key(32+320*row+k))))) cphat)))) j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add pk (word(32+320*row)),320;word(pc + rodata_mld_zetas),1024;word_sub sp (word 48),48;
              word_add sp (word 0x20),1024;word_add sp (word 0x420),1024;word_add sp (word 0x4820),1024]
             [word_sub sp (word 48),48;word_add sp (word 0x20),1024;word_add sp (word 0x420),1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
        memory :> bytes(word_add sp (word 0x20),1024);memory :> bytes(word_add sp (word 0x420),1024)])`;;

let MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC = assume_spec MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC_STMT;;
