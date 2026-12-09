(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_4x_44_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_gamma1_four "sign_gamma1_four_44" (layout "mldsa44_poly_uniform_gamma1_4x")
    0x88b0 false `mld_poly_uniform_gamma1_17`
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_SEEDS MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_SHAKE
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK;;
