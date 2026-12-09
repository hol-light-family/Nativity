(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_tr.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_87_spec.ml";;

let MLDSA87_PK_FROM_SK_CHECK_TR  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_check_tr 0x14bbc 0x14be8 0x14c0c 0x14c7c 2592 0x2d40
  MLDSA87_PK_FROM_SK_COMPARE_TR MLDSA87_PK_FROM_SK_DECISION);;
