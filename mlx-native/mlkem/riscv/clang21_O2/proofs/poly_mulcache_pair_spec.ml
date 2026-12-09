(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/ntt_zetas_spec.ml";;
needs "mlkem/riscv/lib/poly_mulcache.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

let RV32_MULCACHE_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_poly_mulcache_compute";;

let RV32_MULCACHE_PAIR = assuming_proofs (fun () -> RV32_MULCACHE_PAIR_RULE `rv32im_mlkem_multilevel_O2_load1` RV32_MULCACHE_EXEC);;
