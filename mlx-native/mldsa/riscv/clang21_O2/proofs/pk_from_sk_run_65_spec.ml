(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_run.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_enter_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_header_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_recompute_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_t0_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_check_tr_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_result_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_clear_65_spec.ml";;

let MLDSA65_PK_FROM_SK_RUN  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_run 6 5 128 4 `mld_polyeta_unpack_4` 6896 37920
    (layout "mldsa65_pk_from_sk") 0x10498
  MLDSA65_PK_FROM_SK_ENTER MLDSA65_PK_FROM_SK_HEADER MLDSA65_PK_FROM_SK_RECOMPUTE
  MLDSA65_PK_FROM_SK_CHECK_T0 MLDSA65_PK_FROM_SK_CHECK_TR MLDSA65_PK_FROM_SK_RESULT MLDSA65_PK_FROM_SK_CLEAR_AND_RETURN);;
