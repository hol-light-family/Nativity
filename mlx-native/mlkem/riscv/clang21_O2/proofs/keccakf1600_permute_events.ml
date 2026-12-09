(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The events of keccakf1600_permute, as functions of its arguments: the
   witnesses for the existential in its theorem of constant time and memory
   safety (see keccakf1600_permute_spec.ml). The definitions are made here,
   not in the proof file, so that they are made once, before the proofs run
   as jobs. *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_spec.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/keccak_f1600.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;

(* The prologue and epilogue address only the adjusted stack and the caller's
   state. Read their memory events from the same checked decode table. *)
let rv32_keccak_mem_events lo hi =
  let event i =
    let th = option_get((snd MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC).(lo+4*i)) in
    match strip_comb(rand(rand(snd(strip_forall(concl th))))) with
    | Const(op,_),[_;base;imm] when op="riscv_LW" || op="riscv_SW" ->
      let ptr = if base = `SP` then `sp:int32` else if base = `A0` then `a:int32`
                else failwith "unexpected Keccak prologue or epilogue base" in
      let addr = list_mk_icomb "word_add" [ptr;imm] in
      Some(mk_comb((if op="riscv_LW" then `EventLoad:int32#num->32 address_uarch_event`
                    else `EventStore:int32#num->32 address_uarch_event`),mk_pair(addr,`4`)))
    | _ -> None in
  mk_list(List.filter_map event (rev(0--((hi-lo)/4-1))),`:32 address_uarch_event`);;

let rv32_keccak_prologue = new_definition(mk_eq(
  `rv32_keccak_prologue (a:int32) (sp:int32):(32 address_uarch_event)list`,
  rv32_keccak_mem_events 0x6bc4 0x6d60));;
let rv32_keccak_epilogue = new_definition(mk_eq(
  `rv32_keccak_epilogue (a:int32) (sp:int32):(32 address_uarch_event)list`,
  rv32_keccak_mem_events 0x8288 0x8410));;
let rv32_keccak_iteration = new_definition
 `rv32_keccak_iteration (sp:int32) pc i =
   APPEND (if i+1 < 12 then
             [EventJump(word(pc+0x8284),word(pc+0x6d60),T);
              EventJump(word(pc+0x8280),word(pc+0x8284),F)]
           else [EventJump(word(pc+0x8280),word(pc+0x8288),T)])
          (rv32_keccak_pair_trace sp (word_add (word(pc+rodata_mlk_KeccakF_RoundConstants)) (word(16*i+8))))`;;
let rv32_keccak_permute_trace = new_definition
 `rv32_keccak_permute_trace a pc sp ra =
    CONS (EventJump(word(pc+0x8410),ra,T))
     (APPEND (rv32_keccak_epilogue a sp)
      (APPEND (ENUMERATEL 12 (rv32_keccak_iteration sp pc))
              (rv32_keccak_prologue a sp)))`;;
