(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_count_44_spec.ml";;

let MLDSA_SIGN_HINT_SMALL_EQ = prove
 (MLDSA_SIGN_HINT_SMALL_EQ_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT]);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_COUNT  =
  map mldsa_sign44_hint_count (0--3);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_NEXT  =
  map mldsa_sign44_hint_next (0--3);;
