(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_challenge_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE = prove
 (MLDSA_VERIFY_INTERNAL_65_CHALLENGE_STMT,
  MLDSA_VERIFY_CHALLENGE_CALL_TAC "verify_internal_65_challenge_call"
    0xf6d8 (layout "mldsa65_poly_challenge") `word_add sp (word 0x8020):int32`
    `word_add sp (word 0x9860):int32`
    MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE = prove
 (MLDSA_VERIFY_INTERNAL_87_CHALLENGE_STMT,
  MLDSA_VERIFY_CHALLENGE_CALL_TAC "verify_internal_87_challenge_call"
    0x13fe4 (layout "mldsa87_poly_challenge") `word_add sp (word 0xe820):int32`
    `word_add sp (word 0x10860):int32`
    MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
