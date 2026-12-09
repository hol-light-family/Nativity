(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_eta_4x_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_fips204_spec.ml";;

let MLDSA44_POLY_UNIFORM_ETA_4X_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_poly_uniform_eta_fips 2
  MLDSA_NATIVE_POLY_UNIFORM_ETA_4X_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
