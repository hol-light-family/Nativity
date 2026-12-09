(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_full_spec.ml";;

let MLDSA_SIGNING_SK_REGION = prove
 (MLDSA_SIGNING_SK_REGION_STMT,
  REWRITE_TAC[MLD_FIPS204_NUM_OF_BYTELIST_LIST_OF_SEQ;READ_COMPONENT_COMPOSE;READ_BYTES;
              BYTES8_ELEMENT;READ_ELEMENT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `off+n<=k /\ i<n ==> off+i<k`;MULT_SYM]);;
