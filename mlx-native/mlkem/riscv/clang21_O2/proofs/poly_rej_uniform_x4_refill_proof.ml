(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_refill_spec.ml";;

let RV32_REJ_X4_REFILL_LANES = map rv32_rej_refill_rule (0--3);;
