(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_cases_spec.ml";;

let RV32_NOISE_LANES = prove
 (RV32_NOISE_LANES_STMT,
  MESON_TAC[]);;
