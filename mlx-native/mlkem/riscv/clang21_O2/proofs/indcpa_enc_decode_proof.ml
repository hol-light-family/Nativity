(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_decode_spec.ml";;

let RV32_ENC_KEY_DIGIT = prove
 (RV32_ENC_KEY_DIGIT_STMT,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLKEM_SLICE_NUM;ARITH_RULE `0+384*k<=384*k+32`;
     MULT_CLAUSES;EXP;DIV_1;DIV_MOD_EXP_LOW;ARITH_RULE `i<256*k ==> 12*i+12<=8*(384*k)`]);;

let RV32_INDCPA_ENC_DECODE = map RV32_INDCPA_ENC_DECODE_RULE [2;3;4];;
