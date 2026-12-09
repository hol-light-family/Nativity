(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_header_87_spec.ml";;

let MLDSA87_PK_FROM_SK_HEADER  =
  mldsa_pk_from_sk_header 0x14934 0x14ab8 0x2d80;;
