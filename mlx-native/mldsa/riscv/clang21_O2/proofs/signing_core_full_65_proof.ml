(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_65_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign_wide_core (layout "mldsa65_signature_internal") 0x100b0
    (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820 49 48 3309
    rv32_mldsa65_core_full MLDSA_SIGN65_FIPS_LIST_RESULT mld_sign_ok_65 mld_sign_sig_65 MLDSA_SIGN65_DECLASS_OK
    MLDSA_SIGN65_ENTER_EVENTS MLDSA_SIGN65_EXIT_EVENTS MLDSA_SIGN65_REACHED_CHALLENGE rv32_mldsa65_signature_trace
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ITERATIONS_FROM_RESPONSE;;
