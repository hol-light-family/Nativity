(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_order_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST,MLDSA_SIG_UNPACK_HINTS_65_INDEX_STORE  =
  mldsa_sig_unpack_hints_order `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 0xc4c8 0xc4e4 0xc478;;

let MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST,MLDSA_SIG_UNPACK_HINTS_87_INDEX_STORE  =
  mldsa_sig_unpack_hints_order `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 0x1090c 0x10928 0x108b4;;
