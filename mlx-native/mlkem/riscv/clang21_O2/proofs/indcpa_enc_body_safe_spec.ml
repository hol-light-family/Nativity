needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_noise_safe_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_core_safe_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;

let RV32_ENC_MATRIX_K3_AT_SEED_COPIES = assuming_proofs (fun () -> rv32_enc_matrix_k3_rule
  MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES);;

let RV32_INDCPA_ENC_BODY_SAFE_PROOF () = map(fun k->
  let rule=rv32_indcpa_enc_body_rule ~safe_core:(el(k-2) RV32_INDCPA_ENC_CORE_SAFE)
    ~draw:(el(k-2) RV32_INDCPA_ENC_NOISE_SAFE) in
  if k=3 then rule ~matrix:RV32_ENC_MATRIX_K3_AT_SEED_COPIES ~seed_sites:rv32_matrix_seed_copies k else rule k) [2;3;4];;

let RV32_INDCPA_ENC_BODY_SAFE = assuming_proofs RV32_INDCPA_ENC_BODY_SAFE_PROOF;;
