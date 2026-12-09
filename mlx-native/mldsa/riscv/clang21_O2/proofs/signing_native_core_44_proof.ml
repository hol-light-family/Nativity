(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_core_44_spec.ml";;

let MLDSA_SIGN44_NATIVE_LIST_RESULT = prove
 (MLDSA_SIGN44_NATIVE_LIST_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_native_mu;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status]);;

let MLDSA_SIGN44_NATIVE_CORE_FROM_CHALLENGE  =
  mldsa_sign44_core_from_challenge rv32_mldsa44_native_core_full MLDSA_SIGN44_NATIVE_LIST_RESULT;;
