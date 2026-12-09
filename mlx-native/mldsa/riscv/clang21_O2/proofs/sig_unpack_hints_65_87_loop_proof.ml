(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_loop_spec.ml";;

let MLDSA_HINT_INDEX_PREFIX_65_87 = prove
 (MLDSA_HINT_INDEX_PREFIX_65_87_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!k:num. k<j+1 <=> k<j \/ k=j)` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC;REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]]);;

let MLDSA65_HINT_INDEX_BOUNDS,MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP_STMT,MLDSA_SIG_UNPACK_HINTS_65_ORDER_LOOP  =
  mldsa_hint_order_loop `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 0xc4e4 0xc478 mldsa65_hint_index_events
    MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST MLDSA_SIG_UNPACK_HINTS_65_INDEX_STORE;;

let MLDSA87_HINT_INDEX_BOUNDS,MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP_STMT,MLDSA_SIG_UNPACK_HINTS_87_ORDER_LOOP  =
  mldsa_hint_order_loop `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 0x10928 0x108b4 mldsa87_hint_index_events
    MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST MLDSA_SIG_UNPACK_HINTS_87_INDEX_STORE;;
