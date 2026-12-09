(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign_wide_core (layout "mldsa87_signature_internal") 0x199b0
    (layout "mldsa87_poly_challenge") 0x1348c 0x14120 0x1a120 60 64 4627
    rv32_mldsa87_core_full MLDSA_SIGN87_FIPS_LIST_RESULT mld_sign_ok_87 mld_sign_sig_87 MLDSA_SIGN87_DECLASS_OK
    MLDSA_SIGN87_ENTER_EVENTS MLDSA_SIGN87_EXIT_EVENTS MLDSA_SIGN87_REACHED_CHALLENGE rv32_mldsa87_signature_trace
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ITERATIONS_FROM_RESPONSE;;
