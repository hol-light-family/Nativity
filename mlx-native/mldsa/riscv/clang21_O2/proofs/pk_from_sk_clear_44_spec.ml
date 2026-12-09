(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_clear.ml";;

let MLDSA44_PK_FROM_SK_CLEAR_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_clear 44 4 4 0xbf74 [0xbf88;0xbfa0;0xbfc0;0xc014;0xc03c] 0xc09c);;
