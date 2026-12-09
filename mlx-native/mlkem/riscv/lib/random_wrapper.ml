(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/full.ml";;
needs "lib/riscv/calls.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/layout.ml";;

(* Take each complete wrapper from the executable PT_LOAD. The layout bounds
   determine the symbol size, and the execution rule checks the slice. *)

let rv32_wrapper_exec segment prefix symbol =
  let va = layout "load1" in
  let lo,hi = layout_range symbol in
  let bytes = snd(chop_list (lo - va) (dest_list(rhs(concl segment)))) in
  let mc = define_word_list (prefix ^ symbol ^ "_mc")
             (mk_list(fst(chop_list (hi - lo) bytes),`:byte`)) in
  RISCV_IMAGE_EXEC_RULE segment va mc (lo,hi);;

(* The five saved words are addressed below the incoming stack pointer.
   The RNG buffer starts at the 32-byte-aligned local stack pointer.
   Deep calls grow down from that pointer. *)

let RV32_RNG_BUFFER_ALIGNED = prove
 (`!x:int32. aligned 16 (word_and x (word 4294967264))`,
  GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(ISPECL [`word_and (x:int32) (word 4294967264)`; `4`]
                (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BITBLAST_RULE
    `word_and (word_and x (word 4294967264)) (word 15):int32 = word 0`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `n MOD 16 < 4294967296`] THEN ARITH_TAC);;

let RV32_RANDOM_BYTES = prove
 (`!s:riscvstate a n. ?m:byte list.
     LENGTH m = n /\ read (memory :> bytes(a,n)) s = num_of_bytelist m`,
  REPEAT GEN_TAC THEN EXISTS_TAC `bytelist_of_num n (read (memory :> bytes(a,n)) s)` THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[MOD_LT; READ_BYTES_BOUND_ALT]);;

let RV32_RANDOM_INIT_WITH_TAC segment loaded reads =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg)
            [`S0`; `S1`; `S2`; `S3`] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   (vsubst [lhs(concl segment),`bs:byte list`]
     `aligned_bytes_loaded s0 (word(pc+load1)) (bs:byte list)`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
      `val(mf:int32)`; `val(mr:int32)`] loaded) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC reads;;

let RV32_RANDOM_INTRO_WITH_TAC init got ?(saved=20) frame =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int32 = x`;
    WORD_RULE(vsubst[mk_small_numeral frame,`n:num`; mk_small_numeral(frame - saved),`ofs:num`;
                    mk_small_numeral saved,`saved:num`]
      `word_sub (word_add x (word n)) (word saved):int32 = word_add x (word ofs)`)] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  init THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o
               MATCH_MP got) THEN
  SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
     then SUBST1_TAC(SYM th) else failwith "buffer") THEN
    MATCH_ACCEPT_TAC RV32_RNG_BUFFER_ALIGNED; ALL_TAC];;

let RV32_RANDOM_CALL_TAC ?(simps=[]) exec label args next =
  let s = mk_var("s" ^ string_of_int(next - 1),`:riscvstate`) in
  USE_THEN label (MP_TAC o REWRITE_RULE simps o SPECL (map (vsubst[s,`s:riscvstate`]) args)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES; WORD_VAL] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int next);;

let RV32_FORALL_FOUR = prove
 (`!p:num->bool. (!j. j < 4 ==> p j) <=> p 0 /\ p 1 /\ p 2 /\ p 3`,
  GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REFL_TAC);;
