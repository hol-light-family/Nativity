(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_norm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_65_spec.ml";;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_s2_norm (layout "mldsa65_polyveck_unpack_eta_chknorm") 0xd960 128
    `mld_polyeta_unpack_4` (layout "mldsa65_polyeta_unpack")
    MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL [0xd86c;0xd890;0xd8b4;0xd8d8;0xd900;0xd924]);;
