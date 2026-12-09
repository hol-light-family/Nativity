(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_declassified_loop_65_87_spec.ml";;

let MLDSA_SIGN_WIDE_HISTORY_SUFFIX = prove
 (MLDSA_SIGN_WIDE_HISTORY_SUFFIX_STMT,
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[rv32_mldsa_wide_loop_history;APPEND;APPEND_ASSOC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_DECLASSIFIED_LOOP  =
  mldsa_sign_wide_declassified_loop 5 13106 18 mld_sign_declass_65 mld_sign_ok_65 MLDSA_SIGN65_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_BOUNDED_LOOP;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_DECLASSIFIED_LOOP  =
  mldsa_sign_wide_declassified_loop 7 9361 24 mld_sign_declass_87 mld_sign_ok_87 MLDSA_SIGN87_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_BOUNDED_LOOP;;
