(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;

let RV32_MONT_FACTOR = prove
 (`!y z:int32. word_mul (word_mul z (word 0xf3010000)) y =
               word_shl (word_mul (word_mul y z) (word 4294963969)) 16`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_shl; WORD_MUL; WORD_VAL] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_EXP_CONV) THEN
  REWRITE_TAC[GSYM WORD_MUL_ASSOC; WORD_REDUCE_CONV `word_mul (word 4294963969) (word 65536):int32`] THEN
  REWRITE_TAC[WORD_MUL_AC]);;

let RV32_MONT_PRODUCT = prove
 (`!y z:int32. word_zx (word_ushr
      (word_add (word_mul (word_ishr (word_mul (word_mul z (word 0xf3010000)) y) 16)
                          (word 4294963967)) (word_mul y z)) 16):int16 =
    montred_scalar (word_mul y z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RV32_MONT_FACTOR; montred_scalar] THEN
  REWRITE_TAC[BITBLAST_RULE
    `word_ishr (word_shl (v:int32) 16) 16 =
     word_sxfrom 15 (word_subword v (0,16):int32)`;
    BITBLAST_RULE `word_zx(word_ushr (v:int32) 16):int16 = word_zx(word_ishr v 16)`;
    WORD_ADD_SYM]);;
