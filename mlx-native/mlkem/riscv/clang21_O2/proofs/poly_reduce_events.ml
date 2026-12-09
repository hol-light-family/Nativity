(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The events of poly_reduce, as functions of its arguments: the witnesses
   for the existential in its theorem of constant time and memory safety
   (see poly_reduce_spec.ml). The definitions are made here, not in the
   proof file, so that they are made once, before the proofs run as jobs. *)

needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/steps.ml";;
needs "riscv/proofs/consttime.ml";;

let rv32_poly_reduce_loop_events = new_definition
 `rv32_poly_reduce_loop_events (a:int32) pc i =
    [EventJump(word(pc + 96),word(if i + 1 < 256 then pc + 24 else pc + 100),
               (i + 1 < 256));
     EventStore(word_add a (word(2 * i)),2);
     EventLoad(word_add a (word(2 * i)),2)]`;;
