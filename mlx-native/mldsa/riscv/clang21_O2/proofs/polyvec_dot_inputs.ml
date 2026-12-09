(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_dot_montgomery_spec.ml";;

(* The decoder can keep an address as nested word additions or combine
   immediate offsets before applying the byte read. Supply both equalities. *)
let MLDSA_RV32_DOT_ADDRESS_RULE c disp lane =
  let at=vsubst[mk_small_numeral c,`c:num`;mk_small_numeral disp,`d:num`;mk_small_numeral (256*lane),`j:num`] in
  let goal=at `word_add (word_add a (word(c+4*i))) (word d):int32 = word_add a (word(4*(j+i)))` in
  prove(goal,REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD;
    WORD_RULE `word_add (word_add a (word_add x y)) z:int32 = word_add a (word_add (word_add x z) y)`] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REFL_TAC);;

let mldsa_rv32_dot_addresses th =
  let split = CONV_RULE (LAND_CONV (LAND_CONV
    (RAND_CONV (REWR_CONV WORD_ADD) THENC REWR_CONV WORD_ADD_ASSOC))) th in
  let joined = CONV_RULE (LAND_CONV
    (REWR_CONV (GSYM WORD_ADD_ASSOC) THENC RAND_CONV (REWR_CONV (GSYM WORD_ADD)))) split in
  filter (is_eq o concl)
    [REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] th;
     REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th;
     REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ADD_CLAUSES] th;
     REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] split;REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] joined];;

let MLDSA_RV32_DOT_LANE_TAC inputs =
  MAP_EVERY (fun (a,x,j,eq) ->
    let at=vsubst[a,`a:int32`;x,`x:num->int32`;mk_small_numeral(256*j),`j:num`] in
    let th=INST[a,`a:int32`] eq in
    SUBGOAL_THEN (at `aligned 4 (word_add a (word(4*(j+i))):int32) /\
       read(memory :> bytes32(word_add a (word(4*(j+i))))) s0 = x(j+i)`) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    MAP_EVERY (fun addr ->
      let at=vsubst[lhs(concl addr),`p:int32`;x,`x:num->int32`;mk_small_numeral(256*j),`j:num`] in
      SUBGOAL_THEN (at `aligned 4 p /\ read(memory :> bytes32 p) s0 = x(j+i)`) STRIP_ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[addr] THEN ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC])
     (mldsa_rv32_dot_addresses th))
    inputs;;

let MLDSA_RV32_DOT_ITER_TAC exec nsteps inputs events expanded branch =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  MLDSA_RV32_DOT_LANE_TAC inputs THEN
  SUBGOAL_THEN `aligned 4 (word_add r (word(4*i)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--nsteps) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[branch] THEN REPEAT CONJ_TAC THEN
  TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  REWRITE_TAC[ENUMERATEL_ADD1;events;APPEND;GSYM APPEND_ASSOC;
    ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
    FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
  let addresses = flat (map (fun (_,_,_,eq)->mldsa_rv32_dot_addresses eq) inputs) in
  REWRITE_TAC(addresses @ [ADD_CLAUSES]) THEN
  TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN MLDSA_RV32_DOT_VALUE_TAC expanded;;
