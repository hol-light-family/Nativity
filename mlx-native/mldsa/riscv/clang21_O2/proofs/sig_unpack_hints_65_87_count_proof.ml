(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_count_spec.ml";;

let MLDSA_HINT_COUNT_ERROR = prove
 (MLDSA_HINT_COUNT_ERROR_STMT,
  REWRITE_TAC[mld_unpack_hints_ret;mld_unpack_hints_ok;GSYM NOT_LE] THEN MESON_TAC[]);;

let MLDSA_SIG_UNPACK_HINTS_65_COUNT_REJECT  =
  mldsa_sig_unpack_hints_count_reject MLDSA_HINT_COUNT65_EXEC 6 55 3248
    (layout "mldsa65_sig_unpack_hints") 0xc420;;

let MLDSA_SIG_UNPACK_HINTS_87_COUNT_REJECT  =
  mldsa_sig_unpack_hints_count_reject MLDSA_HINT_COUNT87_EXEC 8 75 4544
    (layout "mldsa87_sig_unpack_hints") 0x1085c;;
