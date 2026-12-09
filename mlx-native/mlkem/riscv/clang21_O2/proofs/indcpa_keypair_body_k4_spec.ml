(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_large.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;

let RV32_INDCPA_KEYPAIR_BODY_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_BODY_LARGE_RULE 4 RV32_INDCPA_MATRIX_K4_FULL RV32_INDCPA_NOISE_K4_FULL
    RV32_INDCPA_KEYPAIR_CORE_K4 RV32_INDCPA_KEYPAIR_WIPES_K4 MLKEM1024_INDCPA_KEYPAIR_HASH_FULL);;
