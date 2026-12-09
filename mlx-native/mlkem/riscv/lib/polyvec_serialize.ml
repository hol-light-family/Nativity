(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/polyvec_calls.ml";;

(* Split the vector read once, before the first call mutates the state. *)

let RV32_POLYVEC_PACKED_CHUNK = prove
 (`!k a n (s:riscvstate) j.
     read (memory :> bytes(a,384 * k)) s = n /\ j < k
     ==> read (memory :> bytes(word_add a (word(384 * j)),384)) s =
         (n DIV 2 EXP (3072 * j)) MOD 2 EXP 3072`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;
              ARITH_RULE `3072 * j = 8 * 384 * j`;
              ARITH_RULE `3072 = 8 * 384`; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_POLYVEC_COEFF_CHUNK = prove
 (`!k a (l:int16 list) (s:riscvstate) j.
     read (memory :> bytes(a,512 * k)) s = num_of_wordlist l /\ j < k
     ==> read (memory :> bytes(word_add a (word(512 * j)),512)) s =
         num_of_wordlist (SUB_LIST(256 * j,256) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NUM_OF_WORDLIST_SUB_LIST; DIMINDEX_16] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;
              ARITH_RULE `16 * 256 * j = 8 * 512 * j`;
              ARITH_RULE `16 * 256 = 8 * 512`; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_POLYVEC_SPLIT_BYTES_TAC k split =
  let kt = mk_small_numeral k in
  let rule = CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPEC kt split) in
  FIRST_ASSUM(fun th -> MAP_EVERY (fun j ->
    let bound = EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool`
                                    (mk_small_numeral j) kt)) in
    ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV THENC REWRITE_CONV[WORD_ADD_0])
                        (MATCH_MP rule (CONJ th bound)))) (0--(k-1)));;

let RV32_POLYVEC_PACKED_FIELD = prove
 (`!n k i. i < 256 ==>
    ((n DIV 2 EXP k) MOD 2 EXP 3072 DIV 2 EXP (12*i)) MOD 2 EXP 12 =
    (n DIV 2 EXP (k + 12*i)) MOD 2 EXP 12`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_MOD_EXP_LOW; ARITH_RULE `i < 256 ==> 12*i + 12 <= 3072`] THEN
  REWRITE_TAC[EXP_ADD; DIV_DIV]);;

let RV32_POLYVEC_FROMBYTES_COMPOSE_TAC init steps k =
  init `n:num` THEN
  RV32_POLYVEC_SPLIT_BYTES_TAC k RV32_POLYVEC_PACKED_CHUNK THEN
  steps (fun j ->
    [`read A0 s`; `read A1 s`; vsubst [mk_small_numeral(3072*j),`t:num`]
                                     `(n DIV 2 EXP t) MOD 2 EXP 3072`]) THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC (RV32_POLYVEC_PACKED_FIELD::ADD_CLAUSES::rv32_polyvec_offsets k);
    MLKEM_VEC2_BYTES_TRACE_TAC];;

let RV32_POLYVEC_ALL_SUB_LIST = prove
 (`!P (l:A list) m n. ALL P l ==> ALL P (SUB_LIST(m,n) l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ALL] THEN
  INDUCT_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[SUB_LIST_CLAUSES; ALL]);;

(* Reassemble exactly k 384-byte outputs by the same list and memory
   decompositions as the Arm proofs. *)

let rv32_polyvec_tobytes_join k =
  let blocks = 0--(k-1) in
  let slice j = vsubst [mk_small_numeral(256*j),`off:num`]
                       `SUB_LIST(off,256) (l:int16 list)` in
  let parts = end_itlist (fun a b -> list_mk_icomb "APPEND" [a;b]) (map slice blocks) in
  let expand n = SYM(NUM_REDUCE_CONV(end_itlist (mk_binop `(+):num->num->num`)
                                      (map (fun _ -> mk_small_numeral n) blocks))) in
  prove(vsubst [mk_small_numeral k,`k:num`; mk_small_numeral(256*k),`count:num`;
                mk_small_numeral(384*k),`size:num`]
    `!r (l:int16 list) (s:riscvstate).
       LENGTH l = count /\
       (!j. j < k ==> read (memory :> bytes(word_add r (word(384*j)),384)) s =
                      num_of_wordlist (MAP word_zx (SUB_LIST(256*j,256) l):(12 word)list))
       ==> read (memory :> bytes(r,size)) s =
           num_of_wordlist (MAP word_zx l:(12 word)list)`,
    REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV(RAND_CONV EXPAND_CASES_CONV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(`l:int16 list`,parts)) SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
      ASM_REWRITE_TAC[expand 256; SUB_LIST_SPLIT] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[MAP_APPEND; NUM_OF_WORDLIST_APPEND; LENGTH_MAP; LENGTH_SUB_LIST] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[expand 384; READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let RV32_POLYVEC_TOBYTES_COMPOSE_TAC init steps k =
  init `l:int16 list` THEN
  RV32_POLYVEC_SPLIT_BYTES_TAC k RV32_POLYVEC_COEFF_CHUNK THEN
  steps (fun j ->
    [`read A0 s`; `read A1 s`; vsubst [mk_small_numeral(256*j),`t:num`]
                                     `SUB_LIST(t,256) (l:int16 list)`]) THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC (rv32_polyvec_tobytes_join k) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_ADD_0] THEN ASM_SIMP_TAC[LENGTH_SUB_LIST; RV32_POLYVEC_ALL_SUB_LIST; MIN; ARITH];
    MLKEM_VEC2_BYTES_TRACE_TAC];;

let RV32_POLYVEC_TOBYTES_SAFE_TAC k full =
  let count = mk_small_numeral(256*k) in
  let memory = prove(vsubst [count,`count:num`;mk_small_numeral(512*k),`size:num`]
    `!a (s:riscvstate).
       num_of_wordlist (wordlist_from_memory(a,count) s:int16 list) =
       read (memory :> bytes(a,size)) s`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC NUM_OF_WORDLIST_FROM_MEMORY_GEN THEN
    REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC) in
  RISCV_SAFE_OF_FULL_TAC ~rewrites:[memory]
    ~witnesses:[`l:int16 list`,vsubst [count,`count:num`]
                    `wordlist_from_memory(a,count) s0:int16 list`] full;;

let RV32_POLYVEC_FROMBYTES_UNROLLED_TAC init full exec code wrapper sites =
  let callee = "mlkem_poly_frombytes" in
  let trace = rv32_polyvec_trace full wrapper callee sites
      [`a:int32`,384; `r:int32`,512] [4;8;12] in
  RV32_POLYVEC_FROMBYTES_COMPOSE_TAC (init full trace)
    (RV32_POLYVEC_CALLS_TAC exec code callee sites) (length sites);;

let RV32_POLYVEC_TOBYTES_UNROLLED_TAC init full exec code wrapper sites =
  let callee = "mlkem_poly_tobytes" in
  let trace = rv32_polyvec_trace full wrapper callee sites
      [`a:int32`,512; `r:int32`,384] [4;8;12] in
  RV32_POLYVEC_TOBYTES_COMPOSE_TAC (init full trace)
    (RV32_POLYVEC_CALLS_TAC exec code callee sites) (length sites);;
