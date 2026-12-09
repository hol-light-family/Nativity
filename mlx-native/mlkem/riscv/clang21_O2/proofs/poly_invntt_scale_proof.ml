(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_scale_spec.ml";;

let RV32_INVNTT_SCALE = RV32_INVNTT_SCALE_RULE RV32_MLKEM_INVNTT_EXEC RV32_INVNTT_SCALE_STMT;;
