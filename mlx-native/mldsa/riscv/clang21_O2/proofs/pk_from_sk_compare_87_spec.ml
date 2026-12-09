(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_spec.ml";;

let MLDSA87_PK_FROM_SK_COMPARE_T0  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_compare 0x14b88 3328 `S7` `A2` `A1` `A0`
  [`PC`;`S7`;`A2`;`A3`;`A4`;`A0`;`S5`]);;

let MLDSA87_PK_FROM_SK_COMPARE_TR  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_compare 0x14c0c 64 `A2` `S7` `A3` `A1`
  [`PC`;`A2`;`S7`;`A4`;`A5`;`A1`;`A0`]);;
