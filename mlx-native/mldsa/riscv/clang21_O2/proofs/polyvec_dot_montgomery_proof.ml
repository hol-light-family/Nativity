(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvec_dot_montgomery_spec.ml";;

let MLDSA_RV32_DOT_HIGH_ADD = prove
 (MLDSA_RV32_DOT_HIGH_ADD_STMT,
  REPEAT GEN_TAC THEN BITBLAST_TAC);;

let MLDSA_RV32_DOT_LOW_PRODUCT = prove
 (MLDSA_RV32_DOT_LOW_PRODUCT_STMT,
  SIMP_TAC[WORD_ZX_MUL;DIMINDEX_32;DIMINDEX_64;ARITH;RV32_MLD_ZX_SX_32]);;
