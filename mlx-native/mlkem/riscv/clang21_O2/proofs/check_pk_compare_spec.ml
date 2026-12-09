(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/check_pk_compare.ml";;

let CHECK_KEY_COMPARE_RULE = assuming_proofs (fun () ->
  CHECK_KEY_COMPARE_SEGMENT_RULE `rv32im_mlkem_multilevel_O2_load1`);;
let CHECKPK_COMPARE_RULE = CHECK_KEY_COMPARE_RULE false;;
let CHECKSK_COMPARE_RULE = CHECK_KEY_COMPARE_RULE true;;
