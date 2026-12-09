(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

let MLDSA44_PK_FROM_SK_T0_MASK  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_t0_mask 0xbea4);;

let MLDSA44_PK_FROM_SK_DECISION  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_decision 0xbf24 0xbf70);;
