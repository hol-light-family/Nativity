(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_decode_hints_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_DECODE_HINTS  =
  mldsa_verify_internal_decode_hints "verify_internal_65_decode_hints"
    mldsa_hint_full_at_65 0xf7bc 0xf948
    MLDSA_NATIVE_SIG_UNPACK_HINTS_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_DECODE_HINTS  =
  mldsa_verify_internal_decode_hints "verify_internal_87_decode_hints"
    mldsa_hint_full_at_87 0x140c8 0x14254
    MLDSA_NATIVE_SIG_UNPACK_HINTS_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
