(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Implementations for the joint K-PKE encryption contracts. *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_callees.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_image_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256_32_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_frommsg_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_frombytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d5_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d10_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d11_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
