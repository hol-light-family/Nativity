(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_tail_spec.ml";;

let RV32_REJ_TAIL_RULE = RV32_REJ_TAIL_RULE_FOR `rv32im_mlkem_multilevel_O2_load1`;;
