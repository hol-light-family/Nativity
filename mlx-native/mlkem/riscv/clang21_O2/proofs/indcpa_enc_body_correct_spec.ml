needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_noise_correct_spec.ml";;

let RV32_INDCPA_ENC_BODY_CORRECT_PROOF () = map (fun (k,matrix,draw)->
  rv32_indcpa_enc_body_rule ~functional:true ~matrix ~draw k)
  [2,RV32_ENC_MATRIX_K2_FLAT_CORRECT,RV32_INDCPA_ENC_NOISE_K2_CORRECT;
   3,RV32_ENC_MATRIX_K3_CORRECT,RV32_INDCPA_ENC_NOISE_K3_CORRECT;
   4,RV32_ENC_MATRIX_K4_CORRECT,RV32_INDCPA_ENC_NOISE_K4_CORRECT];;

let RV32_INDCPA_ENC_BODY_CORRECT = assuming_proofs RV32_INDCPA_ENC_BODY_CORRECT_PROOF;;
