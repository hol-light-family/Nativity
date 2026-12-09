(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Implementations for the functional and safety K-PKE encryption contracts. *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_callees.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_k3_sites_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_functional_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_safety_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_safe_spec.ml";;
