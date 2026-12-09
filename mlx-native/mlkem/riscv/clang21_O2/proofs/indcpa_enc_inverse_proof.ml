(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_inverse_spec.ml";;

let RV32_INDCPA_ENC_INVERSE_K2 = rv32_indcpa_enc_inverse_rule 2
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_INVERSE_K3 = rv32_indcpa_enc_inverse_rule 3
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_INVERSE_K4 = rv32_indcpa_enc_inverse_rule 4
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
