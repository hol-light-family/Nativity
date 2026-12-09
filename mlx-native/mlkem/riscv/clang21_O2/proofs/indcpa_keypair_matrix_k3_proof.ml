(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k3_spec.ml";;

let RV32_INDCPA_MATRIX_K3_FULL = RV32_INDCPA_MATRIX_K3_RULE
  MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
