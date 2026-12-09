(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_mulcache_loop_spec.ml";;

let RV32_MULCACHE_LOOP = RV32_MULCACHE_LOOP_RULE `rv32im_mlkem_multilevel_O2_load1` RV32_MULCACHE_EXEC
  RV32_MULCACHE_PAIR rv32_mulcache_events;;
