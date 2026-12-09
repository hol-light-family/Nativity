(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_tr.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_65_spec.ml";;

let MLDSA65_PK_FROM_SK_CHECK_TR  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_check_tr 0x102a0 0x102c8 0x102ec 0x10358 1952 0x2200
  MLDSA65_PK_FROM_SK_COMPARE_TR MLDSA65_PK_FROM_SK_DECISION);;
