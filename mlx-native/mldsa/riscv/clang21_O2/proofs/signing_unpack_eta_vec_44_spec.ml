(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec.ml";;

let mldsa_unpack_eta_vec44 name entry =
  mldsa_unpack_eta_vec name entry (layout "mldsa44_polyeta_unpack") 96 mld_polyeta_unpack_2
    MLDSA_NATIVE_POLYETA_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL [`S0`;`S1`] [8;12;17;25];;

let MLDSA_NATIVE_POLYVECL_UNPACK_ETA_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec44 "mldsa44_polyvecl_unpack_eta" (layout "mldsa44_polyvecl_unpack_eta"));;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec44 "mldsa44_polyveck_unpack_eta" (layout "mldsa44_polyveck_unpack_eta"));;
