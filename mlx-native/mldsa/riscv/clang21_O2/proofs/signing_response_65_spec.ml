(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_65.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_rows_65.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_65_spec.ml";;

let mldsa_sign65_response_path  = assuming_proofs (fun () ->
  mldsa_sign_wide_response_path 6 5 48 55 524092 261692 0xeb7c 0xee30 0xbd20
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_ROWS MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HINT_ROWS MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_FINISH_HINTS
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESET_MU MLDSA_SIGN65_REACHED_CHECKS);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESPONSE_PATHS = map mldsa_sign65_response_path (0--18);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESPONSE  = assuming_proofs (fun () ->
  mldsa_sign_wide_response 18
    (mldsa_sign_wide_response_stmt (mldsa_sign_wide_response_layout 6 5 48 55 524092 261692 0xeb7c 0xee30 0xbd20))
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESPONSE_PATHS);;
