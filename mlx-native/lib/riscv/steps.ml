(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Symbolic simulation of RV32IM code that is part of an image at an offset  *)
(* from its load address pc. The instruction addresses are then sums         *)
(* pc + f + k of the load address, the offset f of the function and the      *)
(* offset k of the instruction; RV32_OFFSET_CONV folds the two numerals so   *)
(* that the addresses match those of the decodes.                            *)
(* ========================================================================= *)

needs "riscv/proofs/base.ml";;

let RV32_OFFSET_CONV =
  let split = REWR_CONV (WORD_RULE
    `word ((n + m) + k):int32 = word_add (word n) (word (m + k))`) in
  fun tm ->
    let _,total = dest_comb tm in
    let partial,last = dest_binop `(+):num->num->num` total in
    let _,first = dest_binop `(+):num->num->num` partial in
    if not (is_numeral first && is_numeral last) then failwith "RV32_OFFSET_CONV"
    else (split THENC RAND_CONV (RAND_CONV NUM_ADD_CONV THENC WORD_REDUCE_CONV)
          THENC REWRITE_CONV[ADD_CLAUSES; WORD_ADD_0; GSYM WORD_ADD]) tm;;

let RV32_SINGLE_STEP_TAC step_tac =
  let step exec sname g =
    remark ("Stepping to state " ^ sname);
    step_tac exec [] sname None (K STRIP_TAC) g in
  GEN_SINGLE_STEP_TAC step DISCARD_OLDSTATE_TAC;;

let RV32_IMAGE_STEPS_TAC =
  let basic = GEN_BASIC_STEP_TAC "RISCV" `riscv` `:riscvstate`
    (fun decodes ths tm -> CONV_RULE
      (RAND_CONV (ONCE_DEPTH_CONV RV32_OFFSET_CONV)) (RISCV_CONV decodes ths tm))
    ALL_TAC in
  let step = GEN_STEP_TAC basic ALL_TAC aligned_bytes_loaded_update
    (fun _ _ -> ()) in
  let single = RV32_SINGLE_STEP_TAC step in
  fun exec steps -> MAP_EVERY (single exec) (statenames "s" steps);;
