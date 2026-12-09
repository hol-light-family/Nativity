(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* From the matrix expansion's return to the first gamma1 call setup.
   These five stores initialize the pointers and rejection threshold
   that later row checks reload. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT =
 `!pc sp e. aligned 4 sp /\ nonoverlapping (word_add sp (word 12),20) (word pc,libmldsa_size)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0xa1b8) /\ read SP s = sp /\ read events s = e)
      (\s. read PC s = word(pc+0xa238) /\ read SP s = sp /\ read S5 s = word 0 /\ read S2 s = word 16381 /\
           read S6 s = word 130994 /\ read S7 s = word_add sp (word 0x7520) /\
           read S9 s = word_add sp (word 0x9c20) /\ read S11 s = word_add sp (word 0x2420) /\
           read(memory :> bytes32(word_add sp (word 28))) s = word 95154 /\
           read(memory :> bytes32(word_add sp (word 24))) s = word_add sp (word 0x2820) /\
           read(memory :> bytes32(word_add sp (word 20))) s = word_add sp (word 0xa420) /\
           read(memory :> bytes32(word_add sp (word 16))) s = word_add sp (word 0x2c20) /\
           read(memory :> bytes32(word_add sp (word 12))) s = word_add sp (word 0xa820) /\
           read events s = APPEND (MAP (\n. EventStore(word_add sp (word n),4)) [12;16;20;24;28]) e)
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;S2;S5;S6;S7;S9;S11] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 12),20)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MATRIX_RETURN_TO_LOOP = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT;;
