(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_rho.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_large_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_k4_spec.ml";;

let RV32_INDCPA_NOISE_K4_SAFE = assuming_proofs (fun () -> RV32_INDCPA_NOISE_LARGE_RULE ~safe:true 4
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;

let RV32_INDCPA_MATRIX_K4_MEMSET = assuming_proofs (fun () -> RV32_INDCPA_MATRIX_K4_RULE ~only_memset:true
  MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let RV32_KEYPAIR_BODY_RHO_K4_PROOF () = RV32_KEYPAIR_BODY_RHO_RULE 4
  (concl RV32_INDCPA_KEYPAIR_BODY_K4) MLKEM1024_INDCPA_KEYPAIR_HASH_FULL
  RV32_INDCPA_MATRIX_K4_MEMSET RV32_INDCPA_NOISE_K4_SAFE RV32_KEYPAIR_CORE_COPY_SITES_K4
  RV32_INDCPA_KEYPAIR_WIPES_K4;;

let RV32_KEYPAIR_BODY_RHO_K4 = assuming_proofs RV32_KEYPAIR_BODY_RHO_K4_PROOF;;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES = assuming_proofs (fun () ->
  RV32_INDCPA_KEYPAIR_ENTRY_RULE ~safe:true 4 15584 3328 21 16
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT RV32_KEYPAIR_BODY_RHO_K4);;
