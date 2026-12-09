(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_calls_spec.ml";;

let MLDSA44_MATRIX_EXPAND_ROW_0_CALL  =
  mldsa44_matrix_call 0 0x951c 0x9558 [];;

let MLDSA44_MATRIX_EXPAND_ROW_1_CALL  =
  mldsa44_matrix_call 1 0x955c 0x95ac [`S3`,3];;

let MLDSA44_MATRIX_EXPAND_ROW_2_CALL  =
  mldsa44_matrix_call 2 0x95b0 0x9600 [`S4`,5];;

let MLDSA44_MATRIX_EXPAND_ROW_3_CALL  =
  mldsa44_matrix_call 3 0x9604 0x9654 [`S3`,7];;

let MLDSA65_MATRIX_EXPAND_GROUP_CALL  =
  mldsa_matrix_group_call 65 5 7 205 0xdde4 0xdeec;;

let MLDSA87_MATRIX_EXPAND_GROUP_CALL  =
  mldsa_matrix_group_call 87 7 14 37 0x12644 0x1279c;;

let MLDSA65_MATRIX_EXPAND_TAIL_28_CALL  =
  mldsa65_matrix_tail_call 3 0xdef8 0xdf14;;

let MLDSA65_MATRIX_EXPAND_TAIL_29_CALL  =
  mldsa65_matrix_tail_call 4 0xdf18 0xdf34;;
