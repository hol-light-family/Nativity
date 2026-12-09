(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_tr.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_44_spec.ml";;

let MLDSA44_PK_FROM_SK_CHECK_TR  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_check_tr 0xbeb8 0xbee0 0xbf04 0xbf70 1312 0x1ac0
  MLDSA44_PK_FROM_SK_COMPARE_TR MLDSA44_PK_FROM_SK_DECISION);;
