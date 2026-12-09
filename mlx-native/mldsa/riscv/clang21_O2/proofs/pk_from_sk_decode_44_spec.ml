(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_norm_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_chknorm_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_44_spec.ml";;

let MLDSA44_PK_FROM_SK_DECODE_AND_NTT  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_decode 4 4 96 2 `mld_polyeta_unpack_2` 0xbdd0
    [0xbde0;0xbdf4;0xbe10;0xbe24] [layout "mldsa44_polyvecl_unpack_eta";
      layout "mldsa44_polyvecl_chknorm";layout "mldsa44_polyveck_unpack_eta_chknorm";
      layout "mldsa44_polyvecl_ntt"]
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_CHKNORM_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
