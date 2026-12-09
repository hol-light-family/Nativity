(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_call_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_CALL_TO_Z  =
  mldsa_signing_larger_challenge "sign_challenge_call_65" (layout "mldsa65_poly_challenge")
    0xeb68 0xc120 0x10820 49 48
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_RETURN_TO_Z;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_CALL_TO_Z  =
  mldsa_signing_larger_challenge "sign_challenge_call_87" (layout "mldsa87_poly_challenge")
    0x1348c 0x14120 0x1a120 60 64
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_RETURN_TO_Z;;
