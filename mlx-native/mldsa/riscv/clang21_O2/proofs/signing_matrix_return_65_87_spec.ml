(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT =
 `!pc sp mu e. aligned 4 sp /\ nonoverlapping (word_add sp (word 24),8) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xe9a4) /\ read SP s = sp /\ read S3 s = mu /\ read events s = e)
     (\s. read PC s = word(pc+0xe9e4) /\ read SP s = sp /\ read S3 s = word 0 /\ read S6 s = mu /\
          read S2 s = word 0x40000 /\ read S4 s = word 524092 /\ read S5 s = word 261692 /\
          read S9 s = word_add sp (word 0xc120) /\ read S11 s = word 5 /\
          read(memory :> bytes32(word_add sp (word 28))) s = word 6144 /\
          read(memory :> bytes32(word_add sp (word 24))) s = word 13105 /\
          read events s = APPEND [EventStore(word_add sp (word 24),4);EventStore(word_add sp (word 28),4)] e)
     (MAYCHANGE [PC;A0;A1;A2;S2;S3;S4;S5;S6;S9;S11] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 24),8)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MATRIX_RETURN_TO_LOOP = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT =
 `!pc sp e. ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0x132e4) /\ read SP s = sp /\ read events s = e)
     (\s. read PC s = word(pc+0x13308) /\ read SP s = sp /\ read S11 s = word 0 /\
          read S2 s = word 0x40000 /\ read S3 s = word 7 /\ read S4 s = word 524168 /\
          read S5 s = word 261768 /\ read S8 s = word_add sp (word 0x14120) /\ read events s = e)
     (MAYCHANGE [PC;A0;S2;S3;S4;S5;S8;S11])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MATRIX_RETURN_TO_LOOP = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT;;
