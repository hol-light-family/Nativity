(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let ENC_DERAND_KEY_HALVES = prove
 (`!a:int32 (s:riscvstate) h.
     LENGTH h = 64 /\ read (memory :> bytes(a,64)) s = num_of_bytelist h ==>
     read (memory :> bytes(a,32)) s = num_of_bytelist(mlkem_slice 0 32 h) /\
     read (memory :> bytes(word_add a (word 32),32)) s = num_of_bytelist(mlkem_slice 32 32 h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MLKEM_SLICE_NUM; ARITH_RULE `0 + 32 <= 64 /\ 32 + 32 <= 64`;
               MULT_CLAUSES; EXP; DIV_1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rand(concl th) = `num_of_bytelist h`)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;
