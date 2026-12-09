(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_large.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;

let RV32_INDCPA_KEYPAIR_BODY_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_BODY_LARGE_RULE 3 RV32_INDCPA_MATRIX_K3_FULL RV32_INDCPA_NOISE_K3_FULL
    RV32_INDCPA_KEYPAIR_CORE_K3 RV32_INDCPA_KEYPAIR_WIPES_K3 MLKEM768_INDCPA_KEYPAIR_HASH_FULL);;
