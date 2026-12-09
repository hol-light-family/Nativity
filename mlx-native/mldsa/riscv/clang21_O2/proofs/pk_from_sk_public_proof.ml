(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_public_spec.ml";;

let MLDSA_PK_FROM_SK_ZERO_BYTE = prove
 (MLDSA_PK_FROM_SK_ZERO_BYTE_STMT,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL[`pk:int32`;`n:num`;`0`;`j:num`;`s:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ASM_REWRITE_TAC[DIV_0;MOD_0]);;

let MLDSA_PK_FROM_SK_RESULT_BYTES = prove
 (MLDSA_PK_FROM_SK_RESULT_BYTES_STMT,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8;MLDSA_PK_FROM_SK_ZERO_BYTE]);;
