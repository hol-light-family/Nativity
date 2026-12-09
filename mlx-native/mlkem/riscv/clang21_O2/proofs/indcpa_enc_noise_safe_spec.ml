needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_noise_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;

let RV32_INDCPA_ENC_NOISE_SAFE_PROOF () =
  [rv32_indcpa_enc_noise_rule ~safety:true 2
     MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
     (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);
   rv32_indcpa_enc_noise_rule ~safety:true 3
     MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE None;
   rv32_indcpa_enc_noise_rule ~safety:true 4
     MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
     (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL)];;

let RV32_INDCPA_ENC_NOISE_SAFE = assuming_proofs RV32_INDCPA_ENC_NOISE_SAFE_PROOF;;
