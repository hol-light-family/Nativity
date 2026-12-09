(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_tables_spec.ml";;

let MLDSA_PREFIX_LOAD0 = prove
 (MLDSA_PREFIX_LOAD0_STMT,
  SIMP_TAC[rv32im_mldsa_multilevel_O2_image; ALL; ADD_CLAUSES]);;

let MLDSA_PREFIX_LOADED_BYTES = prove
 (MLDSA_PREFIX_LOADED_BYTES_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes_loaded] THEN
  DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; read; through;
              NUM_OF_BYTELIST_OF_NUM] THEN SIMP_TAC[MOD_LT; READ_BYTES_BOUND_ALT]);;

let MLDSA_PREFIX_TABLE_WORD = prove
 (MLDSA_PREFIX_TABLE_WORD_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC (ISPECL [`a:int32`; `read memory s`] (INST_TYPE [`:32`,`:N`] VAL_READ_WBYTES)) THEN
  REWRITE_TAC[BYTES32_WBYTES; READ_COMPONENT_COMPOSE; DIMINDEX_32; ARITH_RULE `32 DIV 8 = 4`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[WORD_VAL]);;
