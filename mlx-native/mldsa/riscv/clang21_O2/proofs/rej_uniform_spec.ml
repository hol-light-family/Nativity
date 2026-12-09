(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sampling.ml";;

(* One three-byte candidate. Clang reads byte 1 first, then 0 and 2.
   0x7fe000 is q-1. The accepted path stores the candidate at the old
   counter and increments it; the rejected path leaves the slot alone.
   The scalar sampler and all four lanes inline this block twice, for
   their initial squeeze and the refills. *)
let MLDSA_RV32_REJ_UNIFORM_RULE first sources off temps cand limit ctr out =
  let num = mk_small_numeral in
  let reg r = mk_mconst(r,`:(riscvstate,int32)component`) in
  let saved = mk_list(map reg ("PC"::ctr::temps),`:(riscvstate,int32)component`) in
  let reads = match sources with
    | [r1;r0;r2] -> vsubst [reg r0,`r0:(riscvstate,int32)component`;
                             reg r1,`r1:(riscvstate,int32)component`;
                             reg r2,`r2:(riscvstate,int32)component`]
         `read r0 (s:riscvstate) = (p:int32) /\ read r1 s = word_add p (word 1) /\ read r2 s = word_add p (word 2)`
    | [r] -> vsubst [reg r,`r:(riscvstate,int32)component`; num off,`off:num`]
         `read r (s:riscvstate) = word_sub p (word off):int32`
    | _ -> failwith "unexpected RV32 candidate addressing" in
  let subs = [mk_abs(`s:riscvstate`,reads),`ADDR:riscvstate->bool`;
              reg ctr,`ctr:(riscvstate,int32)component`; reg out,`out:(riscvstate,int32)component`;
              reg limit,`limit:(riscvstate,int32)component`;
              saved,`regs:((riscvstate,int32)component)list`;
              num first,`first:num`; num(first+32),`branch:num`;
              num(first+36),`next:num`; num(first+52),`finish:num`] in
  let template =
   `!pc e p a n (b:num->byte) j old.
      aligned 4 (word pc:int32) /\ aligned 4 a /\ n < 256 /\
      nonoverlapping (word_add a (word(4*n)),4) (word pc,libmldsa_size)
      ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+first) /\ read events s = e /\ ADDR s /\
             read limit s = (word 8380416:int32) /\ read ctr s = (word n:int32) /\ read out s = a /\
             read(memory :> bytes32(word_add a (word(4*n)))) s = old /\
             read(memory :> bytes8 p) s = b(3*j) /\
             read(memory :> bytes8(word_add p (word 1))) s = b(3*j+1) /\
             read(memory :> bytes8(word_add p (word 2))) s = b(3*j+2))
        (\s. let c = mld_rej_uniform_cand b j in
             let keep = val c < 8380417 in
             let dst = word_add a (word(4*n)) in
             read PC s = word(pc+finish) /\ read ctr s = (if keep then word(n+1) else word n) /\
             read(memory :> bytes32 dst) s = (if keep then c else old) /\
             read events s = APPEND
               (APPEND (if keep then [EventStore(dst,4); EventJump(word(pc+branch),word(pc+next),F)]
                 else [EventJump(word(pc+branch),word(pc+finish),T)])
                [EventLoad(word_add p (word 2),1); EventLoad(p,1);
                 EventLoad(word_add p (word 1),1)]) e)
        (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes32(word_add a (word(4*n)))])` in
  let vars,goal = strip_forall template in
  let stmt = list_mk_forall(vars,vsubst subs goal) in
  let exec = MLDSA_SIGNING_EXEC ("rej_uniform_" ^ string_of_int first) (first,first+52) in
  let norm = map (fun i -> WORD_RULE(vsubst [num off,`off:num`; num i,`i:num`;num(off+i),`total:num`]
    `word_add (word_sub p (word off)) (word total) = word_add p (word i):int32`)) (0--2) in
  let value = vsubst [reg cand,`r:(riscvstate,int32)component`]
     `read r (s8:riscvstate) = mld_rej_uniform_cand b j` in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*n)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    (if off = 0 then ALL_TAC else
     MAP_EVERY (fun i ->
       let addr = lhs(concl(el i norm)) in
       let t = vsubst [addr,`addr:int32`; num i,`i:num`]
         `read(memory :> bytes8 addr) (s0:riscvstate) = b(3*j+i)` in
       SUBGOAL_THEN t ASSUME_TAC THENL
        [ASM_REWRITE_TAC(norm @ [WORD_ADD_0; ADD_CLAUSES]); ALL_TAC]) (0--2)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--8) THEN
    SUBGOAL_THEN value (fun th ->
      DISCARD_ASSUMPTIONS_TAC (fun old -> is_eq(concl old) && lhs(concl old) = lhs value) THEN ASSUME_TAC th) THENL
     [ASM_REWRITE_TAC(norm @ [WORD_ADD_0; ADD_CLAUSES; mld_rej_uniform_cand]) THEN BITBLAST_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `val (mld_rej_uniform_cand b j) < 8380417` THEN
    ASM_REWRITE_TAC[APPEND] THEN
    RV32_IMAGE_STEPS_TAC exec [9] THEN
    (let test = `val(mld_rej_uniform_cand b j) < 8380417` in
     FIRST_ASSUM(fun th -> if not(mem (concl th) [test;mk_neg test]) then failwith "case" else
       RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `8380416 < n <=> ~(n < 8380417)`; th]))) THENL
     [RV32_IMAGE_STEPS_TAC exec (10--12) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD; ARITH_RULE `2 EXP 2 = 4`]) THEN
      RV32_IMAGE_STEPS_TAC exec [13]; ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(norm @ [WORD_ADD_0; WORD_SHL_WORD; GSYM WORD_ADD; ARITH_RULE `2 EXP 2 = 4`]));;

let MLDSA_POLY_UNIFORM_INITIAL_CANDIDATE  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7294 ["A5";"A4";"A6"] 0 ["A5";"A4";"A6"] "A4" "A1" "S4" "S1");;

let MLDSA_POLY_UNIFORM_REFILL_CANDIDATE  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7318 ["A2";"A1";"A3"] 0 ["A2";"A1";"A3"] "A1" "S7" "S4" "S1");;

let MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_0  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x749c ["A5";"A4";"A6"] 0 ["A5";"A4";"A6"] "A4" "A1" "S10" "S3");;

let MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_1  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7504 ["A1"] 0x360 ["A5";"A6";"A7"] "A5" "A2" "S11" "T1");;

let MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_2  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7564 ["A1"] 0x6c0 ["A5";"A6";"A7"] "A5" "A2" "S6" "T0");;

let MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_3  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x75cc ["A1";"A6";"A0"] 0 ["A7";"T0";"T1"] "A7" "A3" "S7" "T2");;

let MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_0  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x76b0 ["A2";"A1";"A3"] 0 ["A2";"A1";"A3"] "A1" "S2" "S10" "A4");;

let MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_1  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7710 ["A1"] 0x360 ["A2";"A3";"A4"] "A2" "S2" "S11" "A6");;

let MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_2  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x7764 ["A1"] 0x6c0 ["A2";"A3";"A4"] "A2" "S2" "S6" "A5");;

let MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_3  = assuming_proofs (fun () ->
  MLDSA_RV32_REJ_UNIFORM_RULE
  0x77c4 ["A2";"A1";"A3"] 0 ["A4";"A5";"A6"] "A4" "S2" "S7" "A7");;
