(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_montgomery_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

(* The RV32 compiler accumulates pairs of 32-bit words. Each SLTU records
   the carry into the high half of the corresponding 64-bit sum. *)
let MLDSA_RV32_DOT_HIGH_ADD_STMT =
 `!p q:int64.
   word_subword (word_add p q) (32,32):int32 =
   word_add (word_add (word_subword p (32,32)) (word_subword q (32,32)))
     (word(bitval(val(word_add (word_zx p) (word_zx q):int32) < val(word_zx p:int32))))`;;

let MLDSA_RV32_DOT_HIGH_ADD = assume_spec MLDSA_RV32_DOT_HIGH_ADD_STMT;;

let MLDSA_RV32_DOT_LOW_ADD = SIMP_RULE[DIMINDEX_32;DIMINDEX_64;ARITH]
  (INST_TYPE [`:32`,`:N`;`:64`,`:M`] WORD_ZX_ADD);;

let MLDSA_RV32_DOT_MONTGOMERY = CONV_RULE(DEPTH_CONV WORD_RED_CONV)
  (REWRITE_RULE[riscv_mulh; LET_DEF; LET_END_DEF] (GSYM RV32_MLD_MONTGOMERY_HIGH));;

let MLDSA_RV32_DOT_LOW_PRODUCT_STMT =
 `!x y:int32. word_zx(word_mul (word_sx x) (word_sx y):int64):int32 = word_mul x y`;;

let MLDSA_RV32_DOT_LOW_PRODUCT = assume_spec MLDSA_RV32_DOT_LOW_PRODUCT_STMT;;

let MLDSA_RV32_DOT_EXPAND k =
  let product j =
    let off = mk_small_numeral(256*j) in
    vsubst [off,`off:num`] `word_mul (word_sx ((y:num->int32)(off+i)))
                                        (word_sx ((x:num->int32)(off+i))):int64` in
  let sum = itlist (fun p a -> mk_comb(mk_comb(`word_add:int64->int64->int64`,a),p))
                   (map product (rev(2--(k-1)) @ [0])) (product 1) in
  let step j = CONV_RULE NUM_REDUCE_CONV
     (INST [mk_small_numeral j,`n:num`] (CONJUNCT2 mld_polyvec_dot)) in
  prove(mk_eq(vsubst[mk_small_numeral k,`k:num`] `mld_polyvec_dot k x y i`,sum),
    REWRITE_TAC(CONJUNCT1 mld_polyvec_dot :: map step (0--(k-1))) THEN
    REWRITE_TAC[ADD_CLAUSES;WORD_ADD_0;WORD_MUL_SYM;WORD_ADD_AC]);;

let MLDSA_RV32_DOT_VALUE_TAC expanded =
  REWRITE_TAC[mld_polyvec_pointwise_acc_montgomery;expanded;
    MLDSA_RV32_DOT_MONTGOMERY;MLDSA_RV32_DOT_HIGH_ADD;MLDSA_RV32_DOT_LOW_ADD;
    MLDSA_RV32_DOT_LOW_PRODUCT;LT_NZ;VAL_EQ_0;GSYM WORD_BITVAL;ADD_CLAUSES] THEN REWRITE_TAC[WORD_ADD_AC];;
