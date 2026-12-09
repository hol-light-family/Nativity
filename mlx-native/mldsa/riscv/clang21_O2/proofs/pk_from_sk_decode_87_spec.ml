(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_norm_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_chknorm_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_87_spec.ml";;

let MLDSA87_PK_FROM_SK_DECODE_AND_NTT  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_decode 8 7 96 2 `mld_polyeta_unpack_2` 0x14abc
    [0x14ad0;0x14ae8;0x14b08;0x14b20] [layout "mldsa87_polyvecl_unpack_eta";
      layout "mldsa87_polyvecl_chknorm";layout "mldsa87_polyveck_unpack_eta_chknorm";
      layout "mldsa87_polyvecl_ntt"]
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
