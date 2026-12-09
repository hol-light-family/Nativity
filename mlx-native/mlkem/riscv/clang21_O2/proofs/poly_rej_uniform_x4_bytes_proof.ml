(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_bytes_spec.ml";;

let RV32_REJ_X4_EXTRACT = rv32_rej_x4_bytes_rule false;;

let RV32_REJ_X4_XOR = rv32_rej_x4_bytes_rule true;;
