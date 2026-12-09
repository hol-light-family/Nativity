(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_bytes_spec.ml";;

let MLDSA_SIGNING_BYTES_COMBINE = prove
 (MLDSA_SIGNING_BYTES_COMBINE_STMT,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let MLDSA_SIGNING_BYTES2 = prove
 (MLDSA_SIGNING_BYTES2_STMT,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [ARITH_RULE `2 = 1+1`] THEN REWRITE_TAC[MLDSA_SIGNING_BYTES_COMBINE;
      READ_MEMORY_BYTES_BYTES8] THEN CONV_TAC NUM_REDUCE_CONV);;

let MLDSA_SIGNING_BYTES_APPEND = prove
 (MLDSA_SIGNING_BYTES_APPEND_STMT,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; num_of_bytelist; LENGTH; MULT_CLAUSES; EXP; ADD_CLAUSES] THEN
  GEN_TAC THEN REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;

let MLDSA_SIGNING_PREFIX_PURE = prove
 (MLDSA_SIGNING_PREFIX_PURE_STMT,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[mld_domain_separation_prefix;
    MLDSA_SIGNING_BYTES_COMBINE; MLDSA_SIGNING_BYTES2; num_of_bytelist; VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let MLDSA_SIGNING_PREFIX_HASH = prove
 (MLDSA_SIGNING_PREFIX_HASH_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MLDSA_SIGNING_BYTES_COMBINE; MLDSA_SIGNING_BYTES2;
    WORD_RULE `word_add (word_add p (word 2)) (word l):int32 =
               word_add (word_add p (word l)) (word 2)`;
    WORD_RULE `word_add (word_add (word_add p (word l)) (word 2)) (word 11):int32 =
               word_add (word_add p (word l)) (word 13)`] THEN
  ASM_REWRITE_TAC[mld_domain_separation_prefix; num_of_bytelist; MLDSA_SIGNING_BYTES_APPEND
                  ] THEN
  REWRITE_TAC[prove(`!h. LENGTH(mld_prehash_oid h) = 11`,
                    REWRITE_TAC[mld_prehash_oid; LENGTH] THEN ARITH_TAC)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUM_RING);;
