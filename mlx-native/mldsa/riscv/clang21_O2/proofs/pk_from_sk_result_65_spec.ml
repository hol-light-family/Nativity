(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_result.ml";;

let MLDSA65_PK_FROM_SK_RESULT  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_result 0x1033c 0x1034c 0x10358 1952);;
