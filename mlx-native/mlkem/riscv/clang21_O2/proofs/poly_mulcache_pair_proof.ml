(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_mulcache_pair_spec.ml";;

let RV32_MULCACHE_PAIR = RV32_MULCACHE_PAIR_RULE `rv32im_mlkem_multilevel_O2_load1` RV32_MULCACHE_EXEC;;
