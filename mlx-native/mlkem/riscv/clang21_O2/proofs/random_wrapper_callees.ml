(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* Shared implementations used to close key generation and encapsulation
   in the multilevel image. Each API link loads its remaining callees. *)

needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/randombytes_plt_spec.ml";;

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_xor_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_extract_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_512_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake128_absorb_once_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_spec.ml";;

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;

needs "mlkem/riscv/clang21_O2/proofs/poly_tobytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_mulcache_compute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_mulcache_compute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_add_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k4_spec.ml";;
