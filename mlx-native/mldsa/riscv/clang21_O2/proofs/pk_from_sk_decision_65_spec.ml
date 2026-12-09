(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

let MLDSA65_PK_FROM_SK_T0_MASK  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_t0_mask 0x1028c);;

let MLDSA65_PK_FROM_SK_DECISION  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_decision 0x1030c 0x10358);;
