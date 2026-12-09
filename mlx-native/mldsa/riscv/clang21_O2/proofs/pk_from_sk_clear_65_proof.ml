(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_clear_65_spec.ml";;

let MLDSA65_PK_FROM_SK_CLEAR_AND_RETURN  =
  mldsa_pk_from_sk_clear 65 6 5 0x1035c [0x10374;0x10394;0x103b8;0x1040c;0x10434] 0x10494;;
