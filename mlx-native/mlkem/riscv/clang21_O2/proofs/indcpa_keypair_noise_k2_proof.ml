(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_k2_spec.ml";;

let RV32_INDCPA_NOISE_K2_FULL = RV32_INDCPA_NOISE_K2_RULE
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
