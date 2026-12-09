(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_run_44_spec.ml";;

let MLDSA44_PK_FROM_SK_RUN  =
  mldsa_pk_from_sk_run 4 4 96 2 `mld_polyeta_unpack_2` 5040 23616
    (layout "mldsa44_pk_from_sk") 0xc0a0
  MLDSA44_PK_FROM_SK_ENTER MLDSA44_PK_FROM_SK_HEADER MLDSA44_PK_FROM_SK_RECOMPUTE
  MLDSA44_PK_FROM_SK_CHECK_T0 MLDSA44_PK_FROM_SK_CHECK_TR MLDSA44_PK_FROM_SK_RESULT MLDSA44_PK_FROM_SK_CLEAR_AND_RETURN;;
