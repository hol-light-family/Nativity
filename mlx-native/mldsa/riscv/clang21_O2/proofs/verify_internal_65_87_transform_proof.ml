(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_transform_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_Z_NTT  =
  mldsa_verify_internal_z_ntt 65 5 0xf6b0 0xf6c4 (layout "mldsa65_polyvecl_ntt") 0x8420
    MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_Z_NTT  =
  mldsa_verify_internal_z_ntt 87 7 0x13fbc 0x13fd0 (layout "mldsa87_polyvecl_ntt") 0xec20
    MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_65_ROW_INIT  =
  mldsa_verify_internal_row_init 65 0xf70c 0xf720 6 0x98e0;;

let MLDSA_VERIFY_INTERNAL_87_ROW_INIT  =
  mldsa_verify_internal_row_init 87 0x14018 0x1402c 8 0x108e0;;
