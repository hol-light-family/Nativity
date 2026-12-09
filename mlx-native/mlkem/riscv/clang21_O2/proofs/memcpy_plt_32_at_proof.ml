(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_32_at_spec.ml";;

let RV32_MEMCPY32_RETURN_SITE = prove
 (RV32_MEMCPY32_RETURN_SITE_STMT,
  REWRITE_TAC[rv32_memcpy32_return_site;CONJ_ASSOC]);;

let RV32_MEMCPY32_AT_PLT = prove
 (RV32_MEMCPY32_AT_PLT_STMT,
  REWRITE_TAC[RV32_MEMCPY32_RETURN_SITE] THEN
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC MEMCPY_PLT_SLOT
    (REWRITE_RULE[RV32_MEMCPY32_RETURN_SITE] memcpy32_at_contract) MEMCPY_PLT_TRACE `dst:int32`
    [`dst:int32`;`src:int32`;`len:int32`;`x:num`;`returnaddress:int32`]);;
