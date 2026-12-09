needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_abi_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_rule.ml";;

let rv32_indcpa_enc_correct_rule k full spec =
  let body=el(k-2) RV32_INDCPA_ENC_BODY_CORRECT in
  let variants=map(fun extra->rv32_indcpa_enc_abi_rule ~functional:true k extra full body) [0;16] in
  let th=rv32_indcpa_enc_full_rule ~functional:true k full variants in
  if aconv (concl th) spec then th else failwith "Unexpected functional encryption statement";;

let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_correct_rule 2
  MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT));;
let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_correct_rule 3
  MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT));;
let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_indcpa_enc_correct_rule 4
  MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
  MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT));;
