(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/full.ml";;

(* On RNG failure the seed in the public wrapper is existential, inside
   its postcondition. Keep that same witness when projecting the trace. *)
let mldsa_keypair_public_projection full safe =
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    let th=MATCH_MP(SPEC_ALL full) h in
    let witness,body=dest_exists(concl th) in
    X_CHOOSE_THEN witness (fun run->
      let args,rest=strip_forall body in let ev=hd args in
      (if safe then EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC args THEN DISCH_TAC else
       MAP_EVERY X_GEN_TAC(tl args) THEN DISCH_TAC THEN
       MATCH_MP_TAC(ISPEC `read events:riscvstate->(32 address_uarch_event)list` ENSURES_ANY_INITIAL) THEN X_GEN_TAC ev) THEN
      MP_TAC(SPECL args run) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN SIMP_TAC[] THEN
      (if safe then
         REPEAT GEN_TAC THEN
         FIRST
          [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `seed:num`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 (LABEL_TAC "status") ASSUME_TAC)))) THEN
           ASM_REWRITE_TAC[] THEN EXISTS_TAC `seed:num` THEN ASM_REWRITE_TAC[] THEN
           REMOVE_THEN "status" MP_TAC THEN
           MESON_TAC[EQT_ELIM(WORD_REDUCE_CONV `~((word 0xfffffffd:int32) = word 0)`)] THEN NO_TAC;
           MESON_TAC[]]
       else MESON_TAC[])) th);;
