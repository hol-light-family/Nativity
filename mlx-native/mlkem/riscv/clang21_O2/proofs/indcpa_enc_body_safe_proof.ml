(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_safe_spec.ml";;

let RV32_ENC_MATRIX_K3_AT_SEED_COPIES = rv32_enc_matrix_k3_rule
  MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES;;

let RV32_INDCPA_ENC_BODY_SAFE = RV32_INDCPA_ENC_BODY_SAFE_PROOF ();;
