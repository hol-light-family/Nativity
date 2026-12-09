(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_t0.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_87_spec.ml";;

let MLDSA87_PK_FROM_SK_CHECK_T0  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_check_t0 0x14b70 0x14b88 1568 3328
  MLDSA87_PK_FROM_SK_COMPARE_T0 MLDSA87_PK_FROM_SK_T0_MASK);;
