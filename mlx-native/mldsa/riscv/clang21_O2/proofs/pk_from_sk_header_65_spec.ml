(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_header.ml";;

let MLDSA65_PK_FROM_SK_HEADER  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_header 0x1002c 0x101b0 0x2240);;
