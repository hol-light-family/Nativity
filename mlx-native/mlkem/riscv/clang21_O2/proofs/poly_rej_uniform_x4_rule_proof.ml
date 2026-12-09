(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_rule_spec.ml";;

let RV32_REJ_FOUR_COEFFICIENTS = prove
 (RV32_REJ_FOUR_COEFFICIENTS_STMT,MESON_TAC[]);;
