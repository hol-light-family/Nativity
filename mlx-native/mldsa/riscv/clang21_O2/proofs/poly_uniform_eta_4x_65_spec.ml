(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_seed_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_rejection_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_eta_4x.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_ETA_4X_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_poly_uniform_eta_4x 65 4 (layout "mldsa65_poly_uniform_eta_4x") 0xcc38
    MLDSA65_ETA_4X_SEEDS MLDSA65_ETA_4X_INITIAL_SHAKE MLDSA65_ETA_4X_REJECTION);;
