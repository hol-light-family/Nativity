(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/mlkem_bytes.ml";;

let KECCAK_READ_STATE = prove
 (`!s a (S:1600 word). read (memory :> wbytes a) s = S <=>
                        read (memory :> bytes(a,200)) s = val S`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM VAL_EQ] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; VAL_READ_WBYTES; DIMINDEX_CONV `dimindex(:1600)`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Byte slices of the state, following the clang17 AArch64 XOR proof. *)
let RV32_XOR_CHUNK = prove
 (`!(S:1600 word) m off j k.
        dimindex(:N) = 8 * k /\ off + j + k <= 200
        ==> (val(word_xor S (word(2 EXP (8 * off) * m))) DIV
             2 EXP (8 * (off + j))) MOD 2 EXP (8 * k) =
            val(word_xor
                 (word((val S DIV 2 EXP (8 * (off + j))) MOD 2 EXP (8 * k)))
                 (word((m DIV 2 EXP (8 * j)) MOD 2 EXP (8 * k))):N word)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`8 * (off + j)`; `8 * k`;
                 `word_xor S (word(2 EXP (8 * off) * m)):1600 word`]
         (INST_TYPE [`:N`,`:N`] VAL_WORD_SUBWORD)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `MIN x x = x`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_SUBWORD_XOR] THEN BINOP_TAC THENL
   [REWRITE_TAC[word_subword]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_SUBWORD_WORD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;


let RV32_XOR_CHUNK_1 = prove
 (`!(S:1600 word) m off j.
        off + j + 1 <= 200
        ==> (val(word_xor S (word(2 EXP (8 * off) * m))) DIV
             2 EXP (8 * (off + j))) MOD 2 EXP (8 * 1) =
            val(word_xor (word((val S DIV 2 EXP (8 * (off + j))) MOD 256))
                         (word((m DIV 2 EXP (8 * j)) MOD 256)):byte)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S:1600 word`; `m:num`; `off:num`; `j:num`; `1`]
         (INST_TYPE [`:8`,`:N`] RV32_XOR_CHUNK)) THEN
  ASM_REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let RV32_XOR_LOW = prove
 (`!(S:1600 word) m off.
        off <= 200
        ==> val(word_xor S (word(2 EXP (8 * off) * m))) MOD 2 EXP (8 * off) =
            val S MOD 2 EXP (8 * off)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`0`; `8 * off`;
                 `word_xor S (word(2 EXP (8 * off) * m)):1600 word`]
         (INST_TYPE [`:1600`,`:N`] VAL_WORD_SUBWORD)) THEN
  MP_TAC(ISPECL [`0`; `8 * off`; `S:1600 word`]
         (INST_TYPE [`:1600`,`:N`] VAL_WORD_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`; EXP; DIV_1] THEN
  ASM_SIMP_TAC[ARITH_RULE `off <= 200 ==> MIN (8 * off) 1600 = 8 * off`] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_SUBWORD_XOR] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 WORD_XOR_0)] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_subword; EXP; DIV_1; VAL_WORD;
              DIMINDEX_CONV `dimindex(:1600)`] THEN
  ASM_SIMP_TAC[MOD_MOD_EXP_MIN;
               ARITH_RULE `off <= 200 ==> MIN 1600 (8 * off) = 8 * off`] THEN
  AP_TERM_TAC THEN SIMP_TAC[MOD_MULT; EXP_EQ_0; ARITH_EQ]);;

let RV32_XOR_HIGH = prove
 (`!(S:1600 word) m off len.
        m < 2 EXP (8 * len) /\ off + len <= 200
        ==> val(word_xor S (word(2 EXP (8 * off) * m))) DIV
            2 EXP (8 * (off + len)) =
            val S DIV 2 EXP (8 * (off + len))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`8 * (off + len)`; `1600`;
                 `word_xor S (word(2 EXP (8 * off) * m)):1600 word`]
         (INST_TYPE [`:1600`,`:N`] VAL_WORD_SUBWORD)) THEN
  MP_TAC(ISPECL [`8 * (off + len)`; `1600`; `S:1600 word`]
         (INST_TYPE [`:1600`,`:N`] VAL_WORD_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`; ARITH_RULE `MIN x x = x`] THEN
  SIMP_TAC[MOD_LT; RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ;
           VAL_BOUND_64] THEN
  W(fun (asl,w) ->
    let ts = find_terms (fun t -> can (term_match [] `val(x:1600 word)`) t) w in
    MAP_EVERY (fun t -> MP_TAC(ISPEC (rand t) VAL_BOUND)) ts) THEN
  REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:1600 word. (val x DIV 2 EXP (8 * (off + len))) MOD 2 EXP 1600 =
                  val x DIV 2 EXP (8 * (off + len))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL
   [GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `val(x:1600 word)` THEN
    REWRITE_TAC[DIV_LE] THEN MP_TAC(ISPEC `x:1600 word` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_CONV `dimindex(:1600)`];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  AP_TERM_TAC THEN REWRITE_TAC[WORD_SUBWORD_XOR] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 WORD_XOR_0)] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_CONV `dimindex(:1600)`] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `(2 EXP (8 * off) * m) MOD 2 EXP 1600 < 2 EXP (8 * (off + len))`
   (fun th -> SIMP_TAC[th; DIV_LT; MOD_0]) THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `2 EXP (8 * off) * m` THEN
  REWRITE_TAC[MOD_LE; LEFT_ADD_DISTRIB; EXP_ADD; LT_MULT_LCANCEL] THEN
  ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ]);;

let RV32_XOR_FINAL = prove
 (`!a d (S:1600 word) m off len s:riscvstate.
        off + len <= 200 /\
        read (memory :> bytes(d,len)) s = m /\
        read (memory :> bytes(a,off + len)) s =
        val(word_xor S (word(2 EXP (8 * off) * m))) MOD
        2 EXP (8 * (off + len)) /\
        read (memory :> bytes(word_add a (word(off + len)),200 - (off + len)))
          s = val S DIV 2 EXP (8 * (off + len))
        ==> read (memory :> bytes(a,200)) s =
            val(word_xor S (word(2 EXP (8 * off) * m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m < 2 EXP (8 * len)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `m:num`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC] THEN
  MP_TAC(SPECL [`S:1600 word`; `m:num`; `off:num`; `len:num`] RV32_XOR_HIGH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `200 = (off + len) + (200 - (off + len))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_binary "DIV" (lhs(concl th)) &&
    can (find_term ((=) `word_xor:1600 word->1600 word->1600 word`))
        (lhs(concl th)))) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[DIVISION_SIMP]);;

let RV32_XOR_START = prove
 (`!a (S:1600 word) m off s:riscvstate.
        off <= 200 /\ read (memory :> bytes(a,200)) s = val S
        ==> read (memory :> bytes(a,off + 0)) s =
            val(word_xor S (word(2 EXP (8 * off) * m))) MOD
            2 EXP (8 * (off + 0)) /\
            read (memory :> bytes(word_add a (word(off + 0)),200 - (off + 0)))
              s = val S DIV 2 EXP (8 * (off + 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RV32_XOR_LOW] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `off <= 200 ==> MIN 200 off = off`]);;

let RV32_XOR_REST = prove
 (`!a v p p' s:riscvstate.
        read (memory :> bytes(word_add a (word p),200 - p)) s =
        v DIV 2 EXP (8 * p) /\ p <= p'
        ==> read (memory :> bytes(word_add a (word p'),200 - p')) s =
            v DIV 2 EXP (8 * p')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS])) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. x DIV 2 EXP (8 * d)`) THEN
  REWRITE_TAC[READ_BYTES_DIV; DIV_DIV; GSYM EXP_ADD; GSYM LEFT_ADD_DISTRIB;
              GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `200 - p - d = 200 - (p + d)`]);;

let RV32_XOR_LOAD8 = prove
 (`!a v p q s:riscvstate.
        read (memory :> bytes(word_add a (word p),200 - p)) s =
        v DIV 2 EXP (8 * p) /\ p <= q /\ q < 200
        ==> read (memory :> bytes8(word_add a (word q))) s =
            word((v DIV 2 EXP (8 * q)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`; `v:num`; `p:num`; `q:num`; `s:riscvstate`]
         RV32_XOR_REST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word_add a (word q):int32`; `200 - q`; `v DIV 2 EXP (8 * q)`;
                `0`; `s:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; MULT_CLAUSES; EXP; DIV_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;
let RV32_XOR_BRANCH = prove
 (`!a:int32 off i len. i<len /\ off+len<=200 ==>
   (~(word_add (word_add a (word(off+i))) (word 1) = word_add a (word(off+len))) <=> i+1<len)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[
    GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT;
     ARITH_RULE `i<len /\ off+len<=200 ==> (off+i)+1 < 2 EXP 32`;
     ARITH_RULE `off+len<=200 ==> off+len < 2 EXP 32`] THEN ASM_ARITH_TAC);;

let RV32_XOR_STORED_BYTE = prove
 (`!x y:byte. word_zx (word_xor (word_zx x:int32) (word_zx y)):byte = word_xor x y`,
  BITBLAST_TAC);;
let RV32_XOR_EXTEND_TAC =
  MP_TAC(SPECL [`S:1600 word`;`m:num`;`off:num`;`i:num`] RV32_XOR_CHUNK_1) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[ARITH_RULE `off+(i+1)=(off+i)+1`; READ_MEMORY_BYTES_SNOC] THEN ASM_REWRITE_TAC[RV32_XOR_STORED_BYTE] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `8*((off+i)+1) = 8*(off+i) + 8*1`] THEN
  REWRITE_TAC[EXP_ADD; MOD_MULT_MOD] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;;
