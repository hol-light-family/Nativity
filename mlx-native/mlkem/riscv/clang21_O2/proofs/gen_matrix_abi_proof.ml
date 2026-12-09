(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_abi_spec.ml";;

let RV32_GEN_MATRIX_ABI_K3 = map(fun d->map(rv32_gen_matrix_abi_rule 3 d) [false;true]) [0;16];;

let RV32_GEN_MATRIX_ABI_K4 = map(fun d->map(rv32_gen_matrix_abi_rule 4 d) [false;true]) [0;16];;
