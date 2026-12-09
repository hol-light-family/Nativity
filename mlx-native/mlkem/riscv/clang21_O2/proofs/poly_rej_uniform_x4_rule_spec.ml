(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_abi_spec.ml";;

let RV32_REJ_FOUR_COEFFICIENTS_STMT =
 `!P:num->num->bool. (!j i. j<4 /\ i<256 ==> P j i) <=>
                      (!j. j<4 ==> !i. i<256 ==> P j i)`;;

let RV32_REJ_FOUR_COEFFICIENTS = assume_spec RV32_REJ_FOUR_COEFFICIENTS_STMT;;
