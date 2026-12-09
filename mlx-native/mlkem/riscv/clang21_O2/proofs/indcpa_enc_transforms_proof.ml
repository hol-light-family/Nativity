(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_transforms_spec.ml";;

let RV32_INDCPA_ENC_TRANSFORM_K2 = rv32_indcpa_enc_transform_rule 2
  RV32_KEYPAIR_NTT_CBD_K2 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_TRANSFORM_K3 = rv32_indcpa_enc_transform_rule 3
  RV32_KEYPAIR_NTT_CBD_K3 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_TRANSFORM_K4 = rv32_indcpa_enc_transform_rule 4
  RV32_KEYPAIR_NTT_CBD_K4 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
