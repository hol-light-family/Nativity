(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;
needs "mlkem/riscv/lib/keccak_absorb_state.ml";;
needs "spec/fips202/properties/keccak_fips202.ml";;

(* For a short SHAKE input the domain byte and the terminal bit are distinct. *)
let rv32_keccak_short_padding rate len =
  let num=mk_small_numeral in
  let sizes=vsubst[num rate,`rate:num`;num len,`len:num`;
                   num(8*len),`bits:num`;num(8*(rate-1)),`lastbits:num`] in
  prove
   (sizes `!m. m < 2 EXP bits ==> keccak_absorb_once_state rate 31 len m =
        word_xor (word_xor (word m) (word(2 EXP bits * 31))) (word(2 EXP lastbits * 128))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (sizes `m + 2 EXP bits * 31 < 2 EXP lastbits`) ASSUME_TAC THENL
     [RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[WORD_XOR_DISJOINT_ADD;keccak_absorb_once_state;LET_DEF;LET_END_DEF;
      EQT_ELIM(NUM_REDUCE_CONV(sizes `len DIV rate=0 /\ 0<rate /\ 31<128`));
      keccak_absorb;WORD_XOR_0;MULT_CLAUSES;EXP;DIV_1;KECCAK_PAD_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS (sizes `m+2 EXP bits*(31+2 EXP (lastbits-bits)*128)`) THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT;ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;
