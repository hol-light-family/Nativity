(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The events of poly_frombytes, as functions of its arguments: the
   witnesses for the existential in its theorem of constant time and memory
   safety (see poly_frombytes_spec.ml). The definitions are made here, not
   in the proof file, so that they are made once, before the proofs run as
   jobs. *)

needs "mlkem/riscv/clang21_O2/proofs/poly_frombytes_spec.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/full.ml";;

let rv32_poly_frombytes_clang21_O2_loop_events = new_definition
 `rv32_poly_frombytes_clang21_O2_loop_events (a:int32) (r:int32) pc i =
    [EventJump (word(pc + 64),word(if i + 1 < 128 then pc + 12 else pc + 68),
                (i + 1 < 128));
     EventStore (word_add r (word(4 * i + 2)),2);
     EventStore (word_add r (word(4 * i)),2);
     EventLoad (word_add a (word(3 * i)),1);
     EventLoad (word_add a (word(3 * i + 2)),1);
     EventLoad (word_add a (word(3 * i + 1)),1)]`;;

let rv32_poly_frombytes_clang21_O2_events = new_definition
 `rv32_poly_frombytes_clang21_O2_events a r pc returnaddress =
      CONS (EventJump(word(pc+68),returnaddress,T))
           (ENUMERATEL 128 (rv32_poly_frombytes_clang21_O2_loop_events a r pc))`;;
