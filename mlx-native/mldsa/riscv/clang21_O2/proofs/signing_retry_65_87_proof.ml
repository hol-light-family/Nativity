(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_65_87_spec.ml";;

let MLDSA_SIGNING_LOW16 = prove
 (MLDSA_SIGNING_LOW16_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_USHR;WORD_SHL_WORD;VAL_WORD;DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;
    ARITH_RULE `n<65536 ==> 65536*n<4294967296 /\ n<4294967296`] THEN ARITH_TAC);;

let MLDSA_SIGN65_NONCE_WORD = prove
 (MLDSA_SIGN65_NONCE_WORD_STMT,
  REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES;WORD_SHL_WORD;GSYM WORD_ADD;ARITH_RULE `2 EXP 2*n+n = 5*n`]
  THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `5*n` MLDSA_SIGNING_LOW16) THEN REWRITE_TAC[WORD_SHL_WORD] THEN
  ASM_SIMP_TAC[ARITH_RULE `n<13106 ==> 5*n<65536`]);;

let MLDSA_SIGN87_NONCE_WORD = prove
 (MLDSA_SIGN87_NONCE_WORD_STMT,
  REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES;WORD_SHL_WORD;ARITH_RULE `2 EXP 3*n = 7*n+n`;WORD_ADD;
              WORD_RULE `word_sub (word_add x y) y:int32 = x`] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `7*n` MLDSA_SIGNING_LOW16) THEN REWRITE_TAC[WORD_SHL_WORD] THEN
  ASM_SIMP_TAC[ARITH_RULE `n<9361 ==> 7*n<65536`]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_NONCE_CALL  =
  mldsa_sign_larger_nonce "signature_65_nonce" 5 `S3` 0xe9e4
    (layout "mldsa65_polyvecl_uniform_gamma1") 0xf420 0xbce0 MLDSA_SIGN65_NONCE_WORD;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_NONCE_CALL  =
  mldsa_sign_larger_nonce "signature_87_nonce" 7 `S11` 0x13308
    (layout "mldsa87_polyvecl_uniform_gamma1") 0x18520 0x13ce0 MLDSA_SIGN87_NONCE_WORD;;

let MLDSA_SIGN65_RETRY_TEST  =
  mldsa_sign_retry_test 5 16 13105;;

let MLDSA_SIGN87_RETRY_TEST  =
  mldsa_sign_retry_test 7 20 585;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION  =
  mldsa_sign_larger_decision "signature_65_decision" 5 0xe9e4 0xef4c `S3` `S7`
    `\sp s. read(memory :> bytes32(word_add sp (word 24))) s = word 13105`
    `\sp:int32. [EventLoad(word_add sp (word 24),4)]` MLDSA_SIGN65_RETRY_TEST;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION  =
  mldsa_sign_larger_decision "signature_87_decision" 7 0x13308 0x13870 `S11` `S6`
    `\(sp:int32) (s:riscvstate). T` `\sp:int32. []:(32 address_uarch_event)list` MLDSA_SIGN87_RETRY_TEST;;
