(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_65_87_spec.ml";;

let MLDSA_SIGNING_DECOMPOSE32_HI = prove
 (MLDSA_SIGNING_DECOMPOSE32_HI_STMT,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;mld_decompose_hi_32;
    BITBLAST_RULE `word_ushr (word_shl v 6) 28:int32=word_and (word_ishr v 22) (word 15)`] THEN
  REWRITE_TAC[WORD_SHL_AS_MUL] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE);;

let MLDSA_SIGNING_DECOMPOSE32_LO = prove
 (MLDSA_SIGNING_DECOMPOSE32_LO_STMT,
  REWRITE_TAC[LET_DEF;LET_END_DEF;mld_decompose_lo_32;mld_ct_sel;
    GSYM(WORD_REDUCE_CONV `word_neg(word 8380417):int32`);
    WORD_RULE `word_add a (word_neg(word 8380417)):int32 = word_sub a (word 8380417)`;
    prove(`word_add (word_sub (word_shl h 9) (word_shl h 19)) v:int32 =
           word_sub v (word_mul (word_mul h (word 2)) (word 261888))`,
          REWRITE_TAC[WORD_SHL_AS_MUL] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_RULE);
    WORD_AND_SYM;WORD_XOR_SYM]);;

let MLDSA_SIGNING_DECOMPOSE32_BOUNDS = prove
 (MLDSA_SIGNING_DECOMPOSE32_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_signing_decompose32_iter] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_NATIVE_POLY_DECOMPOSE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_decompose32 "sign_poly_decompose_65" (layout "mldsa65_poly_decompose");;

let MLDSA_NATIVE_POLY_DECOMPOSE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_decompose32 "sign_poly_decompose_87" (layout "mldsa87_poly_decompose");;
