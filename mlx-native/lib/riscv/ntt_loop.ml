(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

let RV32_NTT_OLD_READS_TAC =
  let lo = `start+j:num` and hi = `start+len+j:num` in
  FIRST_ASSUM(fun th -> let _ = dest_forall(concl th) in
    MAP_EVERY (fun i -> MP_TAC(SPEC i th) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (vsubst [i,`idx:num`]
        `~(start <= idx /\ idx < start+j \/ start+len <= idx /\ idx < start+len+j)`)
        (fun no -> REWRITE_TAC[no] THEN DISCH_TAC) THENL [ASM_ARITH_TAC; ALL_TAC]) [lo;hi] THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP (SPEC
       `\i:num. ~(i = start+j) /\ ~(i = start+len+j)`
       (MESON[] `!R P Q. (!i:num. P i ==> Q i) ==> (!i. P i /\ R i ==> Q i)`)) th)));;

let RV32_NTT_ALIGNED_TAC =
  MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;;
