(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_squeeze_cleanup_spec.ml";;

let MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES = prove
 (MLDSA_VERIFY_SQUEEZED_CHALLENGE_BYTES_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPECL [`LENGTH(xs:byte list)`;`num_of_bytelist xs`;`len:num`] MLDSA_SHAKE256_FIRST_OUTPUT) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[BYTELIST_OF_NUM_OF_BYTELIST;EXP_MULT;
    ARITH_RULE `2 EXP 8=256`;NUM_OF_BYTELIST_BOUND]
    (SPECL [`LENGTH(xs:byte list)`;`num_of_bytelist xs`] MLD_FIPS204_SHAKE256_BYTE)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`;`len:num`;`num_of_bytelist(list_of_seq (shake256 xs) len)`;
                `j:num`;`s:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_SIMP_TAC[MLD_NUM_OF_BYTELIST_LIST_OF_SEQ_DIGIT;WORD_VAL]]);;

let MLDSA_VERIFY_INTERNAL_65_SQUEEZE_CLEAR  =
  mldsa_verify_internal_squeeze_clear "verify_internal_65_squeeze_clear"
    0xf87c 0xf8dc 0x9be0 0x9820 768 48 (mldsa_shake256_squeeze_partial 48);;

let MLDSA_VERIFY_INTERNAL_87_SQUEEZE_CLEAR  =
  mldsa_verify_internal_squeeze_clear "verify_internal_87_squeeze_clear"
    0x14188 0x141e8 0x10ce0 0x10820 1024 64 MLDSA_SHAKE256_SQUEEZE64;;
