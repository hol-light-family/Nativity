(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_seed_spec.ml";;

let MLKEM512_NOISE_ETA2_SEED = RV32_NOISE_ETA2_SEED_RULE "mlkem512_poly_getnoise_eta2";;

let MLKEM1024_NOISE_ETA2_SEED = RV32_NOISE_ETA2_SEED_RULE "mlkem1024_poly_getnoise_eta2";;
