(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_clear.ml";;

let MLDSA87_PK_FROM_SK_CLEAR_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_clear 87 8 7 0x14c80 [0x14c98;0x14cb8;0x14ce4;0x14d38;0x14d60] 0x14dc0);;
