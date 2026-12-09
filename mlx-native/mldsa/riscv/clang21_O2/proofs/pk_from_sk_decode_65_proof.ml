(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode_65_spec.ml";;

let MLDSA65_PK_FROM_SK_DECODE_AND_NTT  =
  mldsa_pk_from_sk_decode 6 5 128 4 `mld_polyeta_unpack_4` 0x101b4
    [0x101c4;0x101d8;0x101f8;0x1020c] [layout "mldsa65_polyvecl_unpack_eta";
      layout "mldsa65_polyvecl_chknorm";layout "mldsa65_polyveck_unpack_eta_chknorm";
      layout "mldsa65_polyvecl_ntt"]
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_CHKNORM_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
