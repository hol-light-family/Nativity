(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_65_full_spec.ml";;

let MLDSA_NATIVE_UNPACK_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_unpack_sk "unpack_sk_65_polys" (layout "mldsa65_unpack_sk") ~lanes:(5,6)
    ~stride:128 mld_polyeta_unpack_4
    ~targets:(layout "mldsa65_polyvecl_ntt",layout "mldsa65_polyveck_unpack_eta",
      layout "mldsa65_polyveck_ntt") ~t0_calls:[0xc1d8;0xc1e8;0xc200;0xc210;0xc224;0xc23c]
      ~tail:0xc268
    MLDSA_NATIVE_UNPACK_SK_65_CLANG21_O2_SEEDS_AND_ETA_CALL
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
