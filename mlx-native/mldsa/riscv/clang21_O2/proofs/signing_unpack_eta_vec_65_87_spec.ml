(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_vec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_87_spec.ml";;

let MLDSA_NATIVE_POLYVECL_UNPACK_ETA_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec "mldsa65_polyvecl_unpack_eta" (layout "mldsa65_polyvecl_unpack_eta")
    (layout "mldsa65_polyeta_unpack") 128 mld_polyeta_unpack_4
    MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    [`S0`;`S1`;`S2`] [9;13;18;22;32]);;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec "mldsa65_polyveck_unpack_eta" (layout "mldsa65_polyveck_unpack_eta")
    (layout "mldsa65_polyeta_unpack") 128 mld_polyeta_unpack_4
    MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    [`S0`;`S1`;`S2`] [9;13;18;22;27;38]);;

let MLDSA_NATIVE_POLYVECL_UNPACK_ETA_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec "mldsa87_polyvecl_unpack_eta" (layout "mldsa87_polyvecl_unpack_eta")
    (layout "mldsa87_polyeta_unpack") 96 mld_polyeta_unpack_2
    MLDSA_NATIVE_POLYETA_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    [`S0`;`S1`;`S2`] [9;13;18;22;27;33;44]);;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_eta_vec "mldsa87_polyveck_unpack_eta" (layout "mldsa87_polyveck_unpack_eta")
    (layout "mldsa87_polyeta_unpack") 96 mld_polyeta_unpack_2
    MLDSA_NATIVE_POLYETA_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    [`S0`;`S1`;`S2`] [9;13;18;22;27;33;39;50]);;
