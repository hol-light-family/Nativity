(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_probe_65_87_spec.ml";;

let MLDSA_SIGN_HINT32_OUT_OF_RANGE = prove
 (MLDSA_SIGN_HINT32_OUT_OF_RANGE_STMT,
  REWRITE_TAC[mldsa_sign_hint_inrange_32;mld_make_hint_32] THEN INT_ARITH_TAC);;

let MLDSA_SIGN_HINT32_BOUNDARY = prove
 (MLDSA_SIGN_HINT32_BOUNDARY_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_sign_hint_inrange_32;mld_make_hint_32] THEN
  SUBGOAL_THEN `x=word 4294705408:int32 <=> ival x = -- &261888` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IVAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];
    ASM_CASES_TAC `y:int32=word 0` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let MLDSA_SIGN_HINT32_OUT = prove
 (MLDSA_SIGN_HINT32_OUT_STMT,
  GEN_TAC THEN REWRITE_TAC[mldsa_sign_hint_inrange_32;VAL_WORD_ADD_CASES;INT_IVAL;DIMINDEX_32;VAL_WORD] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_HINT_PROBE  =
  mldsa_signing_wide_hint_probe "sign_hint_probe_65" 0xc350 0xc340 0xc374;;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_HINT_PROBE  =
  mldsa_signing_wide_hint_probe "sign_hint_probe_87" 0x10788 0x10778 0x107ac;;
