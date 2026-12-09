(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_step_spec.ml";;

let MLDSA44_CHALLENGE_ENTRY_STMT =
 `!pc incoming poly seed ra e
     saved0 saved1 saved2 saved3 saved4 saved5 saved6 saved7 saved8.
    aligned 16 incoming /\ nonoverlapping (word_sub incoming (word 416),416) (word(pc + load1),load1_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc + mldsa44_poly_challenge) /\ read SP s = incoming /\ read RA s = ra /\
          C_ARGUMENTS [poly;seed] s /\ read events s = e /\
          read S0 s = saved0 /\ read S1 s = saved1 /\ read S2 s = saved2 /\
          read S3 s = saved3 /\ read S4 s = saved4 /\ read S5 s = saved5 /\
          read S6 s = saved6 /\ read S7 s = saved7 /\ read S8 s = saved8)
     (\s. read PC s = word(pc+0x89e0) /\ read SP s = word_and (word_sub incoming (word 416)) (word 4294967264) /\
          read S0 s = incoming /\ read S1 s = poly /\ read S2 s = seed /\
          read(memory :> bytes32(word_sub incoming (word 4))) s = ra /\
          read(memory :> bytes32(word_sub incoming (word 8))) s = saved0 /\
          read(memory :> bytes32(word_sub incoming (word 12))) s = saved1 /\
          read(memory :> bytes32(word_sub incoming (word 16))) s = saved2 /\
          read(memory :> bytes32(word_sub incoming (word 20))) s = saved3 /\
          read(memory :> bytes32(word_sub incoming (word 24))) s = saved4 /\
          read(memory :> bytes32(word_sub incoming (word 28))) s = saved5 /\
          read(memory :> bytes32(word_sub incoming (word 32))) s = saved6 /\
          read(memory :> bytes32(word_sub incoming (word 36))) s = saved7 /\
          read(memory :> bytes32(word_sub incoming (word 40))) s = saved8 /\
          read events s = APPEND
            (MAP (\i. EventStore(word_sub incoming (word(4+4*i)),4)) [9;8;7;6;5;4;3;2;1;0]) e)
     (MAYCHANGE [PC;SP;S0;S1;S2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_sub incoming (word 40),40)])`;;

let MLDSA44_CHALLENGE_ENTRY = assume_spec MLDSA44_CHALLENGE_ENTRY_STMT;;
