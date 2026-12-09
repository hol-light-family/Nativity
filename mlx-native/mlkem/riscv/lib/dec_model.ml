(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;

let rv32_dec_model at k =
  let param = el(k-2) [mlkem512;mlkem768;mlkem1024] in
  let valid = prove(at `!dk c. LENGTH dk=sklen /\ LENGTH c=ctlen ==>
    (mlkem_decaps_check params dk c <=> num_of_bytelist(mlkem_slice hoff 32 dk) =
        num_of_bytelist(sha3_256(mlkem_slice pkelen eklen dk)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[param;mlkem_decaps_check;mlkem_h] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    ASM_SIMP_TAC[LENGTH_MLKEM_SLICE;LENGTH_SHA3_256;NUM_OF_BYTELIST_INJ;EQ_SYM_EQ]) in
  let alg = REWRITE_RULE[GSYM param]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV)
      (SPECL ((striplist dest_pair (rhs(concl param)))) MLKEM_DECAPS_ALT)) in
  valid,alg;;
