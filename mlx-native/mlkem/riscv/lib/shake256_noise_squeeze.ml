(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;
needs "mlkem/riscv/lib/keccak_absorb_state.ml";;
needs "spec/fips202/properties/keccak_fips202.ml";;

let RV32_SHAKE256_NOISE_BLOCK = prove
 (`!m k n. LENGTH(m:byte list) = 33 /\ n <= 136
     ==> num_of_bytelist(list_of_seq (\j. shake256 m (136*k+j)) n) =
         val(keccak_squeeze (k+1)
             (keccak_absorb_once_state 136 31 33 (num_of_bytelist m))) MOD 2 EXP (8*n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[shake256; keccak_absorb_once_state; LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`512`;`31`;`m:byte list`;`136`;
    `num_of_bytelist m + 2 EXP (8*33) * num_of_bytelist(keccak_pad 136 31 33)`;
    `k:num`;`n:num`] KECCAK_SPONGE_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let RV32_SHAKE256_NOISE_SQUEEZE_STEPS =
  map (fun eq -> REWRITE_RULE[keccak_squeeze]
    (AP_THM(AP_TERM `keccak_squeeze` eq) `S:1600 word`))
    [ARITH_RULE `1=SUC 0`;ARITH_RULE `2=SUC(SUC 0)`];;

let RV32_SHAKE256_NOISE_128 = prove
 (`!m. LENGTH(m:byte list) = 33
     ==> num_of_bytelist(list_of_seq (shake256 m) 128) =
         val(keccak_f1600(keccak_absorb_once_state 136 31 33 (num_of_bytelist m))) MOD 2 EXP 1024`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`m:byte list`;`0`;`128`] RV32_SHAKE256_NOISE_BLOCK) THEN
  ASM_REWRITE_TAC[ARITH;MULT_CLAUSES;ADD_CLAUSES;ETA_AX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC RV32_SHAKE256_NOISE_SQUEEZE_STEPS);;

(* The 192-byte path writes a full block and then copies 56 bytes from
   the next block. READ_BYTES_COMBINE joins those two adjacent outputs. *)
let RV32_SHAKE256_NOISE_192 = prove
 (`!m. LENGTH(m:byte list) = 33
     ==> let x = keccak_f1600(keccak_absorb_once_state 136 31 33 (num_of_bytelist m)) in
         num_of_bytelist(list_of_seq (shake256 m) 192) =
         val x MOD 2 EXP 1088 + 2 EXP 1088 * (val(keccak_f1600 x) MOD 2 EXP 448)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `192=136+56`] THEN
  REWRITE_TAC[NUM_OF_BYTELIST_LIST_OF_SEQ_ADD] THEN
  MP_TAC(SPECL [`m:byte list`;`0`;`136`] RV32_SHAKE256_NOISE_BLOCK) THEN
  MP_TAC(SPECL [`m:byte list`;`1`;`56`] RV32_SHAKE256_NOISE_BLOCK) THEN
  ASM_REWRITE_TAC[ARITH;MULT_CLAUSES;ADD_CLAUSES;ETA_AX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC RV32_SHAKE256_NOISE_SQUEEZE_STEPS THEN MESON_TAC[]);;

let RV32_SHAKE256_NOISE_SPLIT_OUTPUT = prove
 (`!a (s:riscvstate).
    read(memory :> bytes(a,192)) s = read(memory :> bytes(a,136)) s +
      2 EXP 1088 * read(memory :> bytes(word_add a (word 136),56)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `192=136+56`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; ARITH_RULE `8*136=1088`]);;
