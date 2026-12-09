(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/fips204_pk_from_sk_spec.ml";;

let MLDSA_PK_FROM_SK_COLLECT_BYTES = prove
 (MLDSA_PK_FROM_SK_COLLECT_BYTES_STMT,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8;MLDSA_SIGNING_ZERO_BYTES]);;
