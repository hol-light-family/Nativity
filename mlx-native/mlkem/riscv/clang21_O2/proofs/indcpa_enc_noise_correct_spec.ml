(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_noise_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;

let RV32_INDCPA_ENC_NOISE_K2_CORRECT = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule ~functional:true 2
  MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
  (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT));;
let RV32_INDCPA_ENC_NOISE_K3_CORRECT = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule ~functional:true 3
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
  None);;
let RV32_INDCPA_ENC_NOISE_K4_CORRECT = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule ~functional:true 4
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
  (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT));;
