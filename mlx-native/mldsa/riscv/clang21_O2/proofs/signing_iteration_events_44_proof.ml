(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_iteration_events_44_spec.ml";;

let MLDSA_SIGN44_REACHED_TAG = prove
 (MLDSA_SIGN44_REACHED_TAG_STMT,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(fun h->REWRITE_TAC[MATCH_MP (SPEC_ALL MLDSA_SIGN44_REACHED_RELEASE) h]) THEN
  REWRITE_TAC[mld_sign_attempt_declass;LET_DEF;LET_END_DEF;FST;SND;MLDSA_SIGN44_TAG_BOUND] THEN
  W(fun (_,w)->let bytelist=rand(lhand w) in
    MP_TAC(SPEC bytelist NUM_OF_BYTELIST_BOUND)) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ;ARITH_RULE `256 EXP 32=2 EXP 256`] THEN MESON_TAC[]);;
