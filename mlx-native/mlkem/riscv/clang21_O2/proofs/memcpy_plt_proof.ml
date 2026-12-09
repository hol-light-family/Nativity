(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "lib/riscv/libc_plt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_rule.ml";;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT,
  RV32_LIBC_PLT_CORRECT_TAC MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC MEMCPY_PLT_SLOT
    memcpy_contract `dst:int32`
    [`dst:int32`; `src:int32`; `len:int32`; `x:num`; `returnaddress:int32`]);;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT,
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC MEMCPY_PLT_SLOT
    memcpy_safety_contract MEMCPY_PLT_TRACE `dst:int32`
    [`dst:int32`; `src:int32`; `len:int32`; `returnaddress:int32`]);;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT,
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC MEMCPY_PLT_SLOT
    memcpy_full_contract MEMCPY_PLT_TRACE `dst:int32`
    [`dst:int32`; `src:int32`; `len:int32`; `x:num`; `returnaddress:int32`]);;
