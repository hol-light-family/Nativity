(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_norm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly_44_spec.ml";;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_s2_norm (layout "mldsa44_polyveck_unpack_eta_chknorm") 0x9168 96
    `mld_polyeta_unpack_2` (layout "mldsa44_polyeta_unpack")
    MLDSA_NATIVE_POLYETA_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL [0x90c0;0x90e4;0x9108;0x912c]);;
