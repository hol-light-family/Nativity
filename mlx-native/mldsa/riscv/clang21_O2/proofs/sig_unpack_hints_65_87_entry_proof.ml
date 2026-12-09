(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_entry_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_65_CLEAR  =
  mldsa_sig_unpack_hints_clear 6 55 3248 2047 (layout "mldsa65_sig_unpack_hints") 0xc51c
    0xc420 0xc454
    `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`;;

let MLDSA_SIG_UNPACK_HINTS_87_CLEAR  =
  mldsa_sig_unpack_hints_clear 8 75 4544 4096 (layout "mldsa87_sig_unpack_hints") 0x10960
    0x1085c 0x10890
    `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`;;
