(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_full_spec.ml";;

let MLDSA_NATIVE_UNPACK_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_sk "unpack_sk_44_polys" (layout "mldsa44_unpack_sk") ~lanes:(4,4)
    ~stride:96 mld_polyeta_unpack_2
    ~targets:(layout "mldsa44_polyvecl_ntt",layout "mldsa44_polyveck_unpack_eta",
      layout "mldsa44_polyveck_ntt") ~t0_calls:[0x697c;0x698c;0x69a0;0x69b4] ~tail:0x69e0
    MLDSA_NATIVE_UNPACK_SK_44_CLANG21_O2_SEEDS_AND_ETA_CALL
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
