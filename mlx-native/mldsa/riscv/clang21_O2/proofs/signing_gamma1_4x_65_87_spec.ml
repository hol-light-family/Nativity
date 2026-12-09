(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_4x_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_shake_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_unpack_65_87_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_four "sign_gamma1_four_65" (layout "mldsa65_poly_uniform_gamma1_4x")
    0xd178 true `mld_poly_uniform_gamma1_19`
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_SEEDS MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_SHAKE
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_UNPACK);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_four "sign_gamma1_four_87" (layout "mldsa87_poly_uniform_gamma1_4x")
    0x11524 true `mld_poly_uniform_gamma1_19`
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_SEEDS MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_SHAKE
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_UNPACK);;
