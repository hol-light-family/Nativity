(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "lib/riscv/libc_plt.ml";;

let MEMSET_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_memset + 8192))) (word 148):int32 =
   word(pc + got_memset)`);;

let MEMSET_PLT_TRACE =
 `\pc dst c len ra.
    APPEND (external_events (dst:int32) (c:int32) (len:int32) (ra:int32))
      [EventJump (word(pc + (plt_memset + 8)),f:int32,T);
       EventLoad (word(pc + got_memset),4)]`;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT,
  RV32_LIBC_PLT_CORRECT_TAC MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_EXEC MEMSET_PLT_SLOT
    memset_contract `dst:int32`
    [`dst:int32`; `c:int32`; `len:int32`; `returnaddress:int32`]);;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT,
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_EXEC MEMSET_PLT_SLOT
    memset_safety_contract MEMSET_PLT_TRACE `dst:int32`
    [`dst:int32`; `c:int32`; `len:int32`; `returnaddress:int32`]);;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT,
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_EXEC MEMSET_PLT_SLOT
    memset_full_contract MEMSET_PLT_TRACE `dst:int32`
    [`dst:int32`; `c:int32`; `len:int32`; `returnaddress:int32`]);;
