(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/compress_group.ml";;
needs "mlkem/riscv/lib/polyvec_serialize.ml";;

(* A block of 256 fields occupies exactly 32*bits bytes. Split both
   memory and the reference sum at that boundary. *)
let RV32_COMPRESS_JOIN_RULE bits =
  let at = vsubst [mk_small_numeral bits,`bits:num`; mk_small_numeral(32*bits),`packed:num`] in
  prove(at `!k (r:int32) (s:riscvstate) (f:num->num).
    (!j. j<k ==> read(memory :> bytes(word_add r (word(packed*j)),packed)) s =
                nsum {i | i<256} (\i. f(256*j+i)*2 EXP (bits*i)))
    ==> read(memory :> bytes(r,packed*k)) s =
        nsum {i | i<256*k} (\i. f i*2 EXP (bits*i))`,
    INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES;READ_MEMORY_BYTES_TRIVIAL;NSUM_CLAUSES_NUMSEG_LT]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:int32`;`s:riscvstate`;`f:num->num`]) THEN
    ANTS_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
    REWRITE_TAC[LT] THEN ASM_SIMP_TAC[ARITH_RULE `m*SUC k=m*k+m`; RV32_PACKED_GROUP_EXTEND; NSUM_LT_ADD] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[EQ_ADD_LCANCEL; GSYM NSUM_LMUL] THEN
    MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[LEFT_ADD_DISTRIB;EXP_ADD;
      ARITH_RULE(at `bits*(256*k)=8*(packed*k)`); MULT_AC]);;

let RV32_POLYVEC_COMPRESS_COMPOSE_TAC bits k depth steps =
  POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(rv32_polyvec_offsets k)) THEN
  steps (fun j ->
    let w = if j=0 then `x:num->int16` else vsubst [mk_small_numeral(256*j),`t:num`] `\i. (x:num->int16)(t+i)` in
    [`read events s`;`read A0 s`;`read A1 s`;w;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] @
    (if depth = 0 then [] else [`read SP s`]) @ [`read RA s`]) THEN
  (if depth=0 then ALL_TAC else
    let normalize = WORD_RULE(vsubst [mk_small_numeral(depth+16),`total:num`;mk_small_numeral depth,`depth:num`]
     `(word_sub (word_add sp (word total)) (word depth):int32 = word_add sp (word 16)) /\
      (word_sub (word_add sp (word depth)) (word depth):int32 = sp)`) in
    RULE_ASSUM_TAC(REWRITE_RULE[normalize]) THEN REWRITE_TAC[normalize] THEN
    CONJ_TAC THENL [ALL_TAC; MONOTONE_MAYCHANGE_TAC]) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    (let field = vsubst [mk_small_numeral(1 lsl (bits+1)),`scale:num`;
                        mk_small_numeral(1 lsl bits),`fields:num`]
                 `\i. ((scale*val((x:num->int16)i)+3329) DIV 6658) MOD fields` in
    W(fun (_,w) -> MATCH_MP_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV THENC TOP_DEPTH_CONV BETA_CONV)
      (SPECL [mk_small_numeral k;`r:int32`;rand(lhs w);field]
             (RV32_COMPRESS_JOIN_RULE bits))))) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MLKEM_VEC2_BYTES_TRACE_TAC];;
