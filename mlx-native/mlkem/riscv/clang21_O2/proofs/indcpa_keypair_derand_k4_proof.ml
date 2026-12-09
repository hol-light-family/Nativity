(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_large.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_k4_spec.ml";;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(RV32_INDCPA_KEYPAIR_ENTRY_RULE 4 15584 3328 21 16 MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
    RV32_INDCPA_KEYPAIR_BODY_K4));;
