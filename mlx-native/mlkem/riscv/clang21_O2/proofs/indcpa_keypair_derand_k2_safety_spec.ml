(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_rho.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k2_spec.ml";;

let RV32_INDCPA_NOISE_K2_SAFE = assuming_proofs (fun () -> RV32_INDCPA_NOISE_K2_RULE ~safe:true
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;

let RV32_KEYPAIR_BODY_RHO_K2_PROOF () = RV32_KEYPAIR_BODY_RHO_RULE 2
  (concl RV32_INDCPA_KEYPAIR_BODY_K2) MLKEM512_INDCPA_KEYPAIR_HASH_FULL
  RV32_INDCPA_MATRIX_K2_FULL RV32_INDCPA_NOISE_K2_SAFE RV32_KEYPAIR_CORE_COPY_SITES_K2
  RV32_INDCPA_KEYPAIR_WIPES_K2;;

let RV32_KEYPAIR_BODY_RHO_K2 = assuming_proofs RV32_KEYPAIR_BODY_RHO_K2_PROOF;;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES = assuming_proofs (fun () ->
  RV32_INDCPA_KEYPAIR_ENTRY_RULE ~safe:true 2 5856 3328 20 16
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT RV32_KEYPAIR_BODY_RHO_K2);;
