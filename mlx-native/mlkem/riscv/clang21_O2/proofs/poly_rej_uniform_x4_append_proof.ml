(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_append_spec.ml";;

let RV32_REJ_PREFIX_DISJOINT = prove
 (RV32_REJ_PREFIX_DISJOINT_STMT,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let RV32_REJ_X4_REFILL = RV32_REJ_X4_REFILL_PROOF ();;
