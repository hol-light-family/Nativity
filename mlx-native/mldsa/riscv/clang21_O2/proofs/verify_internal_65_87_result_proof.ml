(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_result_spec.ml";;

let MLDSA_VERIFY65_RESULT = prove
 (MLDSA_VERIFY65_RESULT_STMT,
  mldsa_verify_result_tac mldsa_verify65_ok);;

let MLDSA_VERIFY87_RESULT = prove
 (MLDSA_VERIFY87_RESULT_STMT,
  mldsa_verify_result_tac mldsa_verify87_ok);;
