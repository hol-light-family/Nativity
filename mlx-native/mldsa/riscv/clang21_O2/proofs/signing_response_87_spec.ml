(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_rows_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_87_spec.ml";;

let mldsa_sign87_response_path  = assuming_proofs (fun () ->
  mldsa_sign_wide_response_path 8 7 64 75 524168 261768 0x134a0 0x13754 0x13d20
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROWS MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HINT_ROWS MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_FINISH_HINTS
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESET_MU MLDSA_SIGN87_REACHED_CHECKS);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESPONSE_PATHS = map mldsa_sign87_response_path (0--24);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESPONSE  = assuming_proofs (fun () ->
  mldsa_sign_wide_response 24
    (mldsa_sign_wide_response_stmt (mldsa_sign_wide_response_layout 8 7 64 75 524168 261768 0x134a0 0x13754 0x13d20))
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESPONSE_PATHS);;
