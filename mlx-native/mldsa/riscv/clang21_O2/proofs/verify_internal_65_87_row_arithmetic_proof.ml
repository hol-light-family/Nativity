(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_arithmetic_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_ROW_ARITHMETIC  =
  mldsa_verify_internal_row_arithmetic 65 6 0xf744 0xf7bc 0x8020 (layout "mldsa65_unpack_pk_t1")
    MLDSA_NATIVE_UNPACK_PK_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_ROW_ARITHMETIC  =
  mldsa_verify_internal_row_arithmetic 87 8 0x14050 0x140c8 0xe820 (layout "mldsa87_unpack_pk_t1")
    MLDSA_NATIVE_UNPACK_PK_T1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
