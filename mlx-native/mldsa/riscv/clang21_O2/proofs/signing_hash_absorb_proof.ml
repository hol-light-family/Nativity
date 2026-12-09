(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_absorb_spec.ml";;

let MLDSA_SIGNING_ABSORB_EMPTY = prove
 (MLDSA_SIGNING_ABSORB_EMPTY_STMT,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[mld_keccak_absorb;LET_DEF;LET_END_DEF;ADD_CLAUSES;MULT_CLAUSES;
               DIV_LT;MOD_LT;mld_keccak_absorb_blocks;DIV_0;MOD_0;WORD_XOR_0]);;

let MLDSA_SIGNING_H44_ABSORB2  =
  mldsa_signing_hash_absorb 0xabbc 8 `S4` `S5`;;

let MLDSA_SIGNING_H44_ABSORB3  =
  mldsa_signing_hash_absorb 0xabd4 8 `S2` `S3`;;
