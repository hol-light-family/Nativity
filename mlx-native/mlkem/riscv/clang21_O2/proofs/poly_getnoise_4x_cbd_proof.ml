(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_cbd_spec.ml";;

let MLKEM512_NOISE4_CBD = RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false false;;

let MLKEM512_NOISE4_CBD_THREE = RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false true;;

let MLKEM768_NOISE4_CBD = RV32_NOISE_CBD_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false false;;

let MLKEM768_NOISE4_CBD_THREE = RV32_NOISE_CBD_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false true;;

let MLKEM1024_NOISE4_CBD = RV32_NOISE_CBD_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false false;;

let MLKEM1024_NOISE4_CBD_THREE = RV32_NOISE_CBD_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false true;;

let MLKEM512_NOISE1122_CBD = RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1122_4x" 192 true false;;
