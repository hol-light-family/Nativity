(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_run.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_enter_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_header_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_recompute_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_t0_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_tr_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_result_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_clear_87_spec.ml";;

let MLDSA87_PK_FROM_SK_RUN  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_run 8 7 96 2 `mld_polyeta_unpack_2` 9776 64544
    (layout "mldsa87_pk_from_sk") 0x14dc4
  MLDSA87_PK_FROM_SK_ENTER MLDSA87_PK_FROM_SK_HEADER MLDSA87_PK_FROM_SK_RECOMPUTE
  MLDSA87_PK_FROM_SK_CHECK_T0 MLDSA87_PK_FROM_SK_CHECK_TR MLDSA87_PK_FROM_SK_RESULT MLDSA87_PK_FROM_SK_CLEAR_AND_RETURN);;
