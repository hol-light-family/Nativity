(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_seed_spec.ml";;

let MLKEM512_NOISE4_SEED = RV32_NOISE4_SEED_RULE "mlkem512_poly_getnoise_eta1_4x";;

let MLKEM768_NOISE4_SEED = RV32_NOISE4_SEED_RULE "mlkem768_poly_getnoise_eta1_4x";;

let MLKEM1024_NOISE4_SEED = RV32_NOISE4_SEED_RULE "mlkem1024_poly_getnoise_eta1_4x";;

let MLKEM512_NOISE1122_SEED = RV32_NOISE4_SEED_RULE "mlkem512_poly_getnoise_eta1122_4x";;
