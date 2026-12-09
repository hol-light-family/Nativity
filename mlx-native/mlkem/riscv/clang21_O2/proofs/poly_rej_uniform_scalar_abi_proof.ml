(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_abi_spec.ml";;

let RV32_REJ_SCALAR_ABI_ALIGNED = rv32_rej_scalar_abi_rule 0;;

let RV32_REJ_SCALAR_ABI_REALIGNED = rv32_rej_scalar_abi_rule 16;;
