(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_iterations_65_87.ml";;

let rv32_mldsa87_attempt_trace,MLDSA_SIGN87_ATTEMPT_EVENTS_FROM_RESPONSE =
  mldsa_sign_wide_attempt_events "rv32_mldsa87_attempt_trace" MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_FROM_RESPONSE;;

let rv32_mldsa87_iteration_trace =
  mldsa_sign_wide_iteration_trace "rv32_mldsa87_iteration_trace" rv32_mldsa87_attempt_trace;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ITERATIONS_FROM_RESPONSE  = assuming_proofs (fun () ->
  mldsa_sign_wide_iterations 8 7 524168 261768 4627 0x13d20 0x1a160 0x13308
    (layout "mldsa87_poly_challenge") 0x1348c 60 64 9361
    mld_sign_declass_87 mld_sign_ok_87 mld_sign_sig_87 MLDSA_SIGN87_DECLASS_OK
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_DECLASSIFIED_LOOP MLDSA_SIGN87_DECISION_PRESERVES MLDSA_SIGN87_DECISION_BOUNDS
    MLDSA_SIGN87_REACHED_RELEASE MLDSA_SIGN87_REACHED_TAG MLDSA_SIGN87_LAST_SIGNATURE
    rv32_mldsa87_iteration_trace MLDSA_SIGN87_ATTEMPT_EVENTS_FROM_RESPONSE);;
