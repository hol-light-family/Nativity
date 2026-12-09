(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_tomont_loop_spec.ml";;

let RV32_TOMONT_LOOP = RV32_TOMONT_LOOP_RULE RV32_TOMONT_EXEC RV32_TOMONT_LOOP_STMT;;
