(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/lib/poly_loop.ml";;

let RV32_POLY_ADD_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_poly_add";;

let rv32_poly_add_events = new_definition
 `rv32_poly_add_events r b pc i =
    [EventJump(word(pc+0x9fec),word(if i+1 < 256 then pc+0x9fd4 else pc+0x9ff0):int32,(i+1 < 256));
     EventStore(word_add r (word(2*i)),2); EventLoad(word_add b (word(2*i)),2);
     EventLoad(word_add r (word(2*i)),2)]`;;

let RV32_POLY_ADD_LOOP_STMT =
 `!e r b x y pc.
    aligned 2 r /\ aligned 2 b /\ ALL (nonoverlapping (r,512)) [word(pc+load1),load1_size; b,512]
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
           read PC s = word(pc+0x9fd4) /\ read A0 s = r /\ read A1 s = b /\
           read A2 s = word_add b (word 512) /\
           (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
           (!j. j < 256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j) /\
           read events s = e)
      (\s. read PC s = word(pc+0x9ff0) /\
           (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_add (x j) (y j)) /\
           read events s = APPEND (ENUMERATEL 256 (rv32_poly_add_events r b pc)) e)
      (MAYCHANGE [PC; A0; A1; A3; A4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let RV32_POLY_ADD_LOOP = assume_spec RV32_POLY_ADD_LOOP_STMT;;
