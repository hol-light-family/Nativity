(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The events of keccakf1600_extract_bytes, as functions of its arguments:
   the witnesses for the existential in its theorem of constant time and
   memory safety (see keccakf1600_extract_bytes_spec.ml). The definitions
   are made here, not in the proof file, so that they are made once, before
   the proofs run as jobs. *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_extract_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/keccakf1600_extract_bytes.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "lib/riscv/full.ml";;
needs "mlkem/riscv/lib/keccak_x4_bytes.ml";;
needs "lib/riscv/steps.ml";;

let rv32_keccak_extract_iter = new_definition
 `rv32_keccak_extract_iter (a:int32) (d:int32) off len pc i =
    [EventJump(word(pc+0x6a20),word(if i+1 < len then pc+0x6a10 else pc+0x6a24),(i+1 < len));
     EventStore(word_add d (word i),1); EventLoad(word_add a (word(off+i)),1)]`;;

let rv32_keccak_extract_trace = new_definition
 `rv32_keccak_extract_trace a d off len pc (ra:int32) =
    CONS (EventJump(word(pc+0x6a24),ra,T))
     (APPEND (ENUMERATEL len (rv32_keccak_extract_iter a d off len pc))
        [EventJump(word(pc+0x6a04),word(if len=0 then pc+0x6a24 else pc+0x6a08),(len=0))])`;;
