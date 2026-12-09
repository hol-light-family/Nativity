(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_65_87_header_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_full_spec.ml";;

let MLDSA_NATIVE_UNPACK_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_sk "unpack_sk_87_polys" (layout "mldsa87_unpack_sk") ~lanes:(7,8)
    ~stride:96 mld_polyeta_unpack_2
    ~targets:(layout "mldsa87_polyvecl_ntt",layout "mldsa87_polyveck_unpack_eta",
      layout "mldsa87_polyveck_ntt") ~t0_calls:[0x105d0;0x105e0;0x105f8;0x10608;0x1061c;
      0x10634;0x1064c;0x10668] ~tail:0x10694
    MLDSA_NATIVE_UNPACK_SK_87_CLANG21_O2_SEEDS_AND_ETA_CALL
    MLDSA_NATIVE_POLYVECL_UNPACK_ETA_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_UNPACK_ETA_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
