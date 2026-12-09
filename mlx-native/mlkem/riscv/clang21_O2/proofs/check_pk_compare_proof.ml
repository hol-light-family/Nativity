(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/check_pk_compare_spec.ml";;

let CHECK_KEY_COMPARE_RULE =
  CHECK_KEY_COMPARE_SEGMENT_RULE `rv32im_mlkem_multilevel_O2_load1`;;
