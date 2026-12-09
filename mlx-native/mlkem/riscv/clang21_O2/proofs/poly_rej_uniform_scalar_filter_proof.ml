(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_filter_spec.ml";;

let RV32_REJ_SCALAR_INITIAL_FILTER = rv32_rej_scalar_filter_rule true;;

let RV32_REJ_SCALAR_REFILL_FILTER = rv32_rej_scalar_filter_rule false;;
