(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_squeeze_spec.ml";;

let RV32_REJ_X4_SQUEEZE_1 = rv32_rej_squeeze4_rule 1;;

let RV32_REJ_X4_SQUEEZE_3 = rv32_rej_squeeze4_rule 3;;
