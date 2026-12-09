(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_iterations_65_87.ml";;

let rv32_mldsa65_attempt_trace,MLDSA_SIGN65_ATTEMPT_EVENTS_FROM_RESPONSE =
  mldsa_sign_wide_attempt_events "rv32_mldsa65_attempt_trace" MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_FROM_RESPONSE;;

let rv32_mldsa65_iteration_trace =
  mldsa_sign_wide_iteration_trace "rv32_mldsa65_iteration_trace" rv32_mldsa65_attempt_trace;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ITERATIONS_FROM_RESPONSE  = assuming_proofs (fun () ->
  mldsa_sign_wide_iterations 6 5 524092 261692 3309 0xbd20 0x10850 0xe9e4
    (layout "mldsa65_poly_challenge") 0xeb68 49 48 13106
    mld_sign_declass_65 mld_sign_ok_65 mld_sign_sig_65 MLDSA_SIGN65_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_DECLASSIFIED_LOOP MLDSA_SIGN65_DECISION_PRESERVES MLDSA_SIGN65_DECISION_BOUNDS
    MLDSA_SIGN65_REACHED_RELEASE MLDSA_SIGN65_REACHED_TAG MLDSA_SIGN65_LAST_SIGNATURE
    rv32_mldsa65_iteration_trace MLDSA_SIGN65_ATTEMPT_EVENTS_FROM_RESPONSE);;
