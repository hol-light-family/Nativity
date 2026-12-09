(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_enter.ml";;

let MLDSA65_PK_FROM_SK_ENTER  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_enter (layout "mldsa65_pk_from_sk") 0x1af0);;
