(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

let MLDSA_PK_FROM_SK_DIFF_MASK = prove
 (MLDSA_PK_FROM_SK_DIFF_MASK_STMT,
  REWRITE_TAC[mld_ct_memcmp;MLDSA_VERIFY_DIFF_ZERO]);;
