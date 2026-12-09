(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;

let RV32_KEYPAIR_STACK_NONNULL = prove
 (RV32_KEYPAIR_STACK_NONNULL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check(is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`0`;`i:num`] THEN ASM_REWRITE_TAC[WORD_ADD_0;LT_0] THEN ARITH_TAC);;
