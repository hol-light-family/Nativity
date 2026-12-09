(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/randombytes_plt_spec.ml";;

let RANDOMBYTES_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_randombytes + 8192))) (word 136):int32 =
   word(pc + got_randombytes)`);;

let RANDOMBYTES_PLT_TRACE = rv32_randombytes_plt_trace `plt_randombytes:num` `got_randombytes:num`;;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT,
  RV32_LIBC_PLT_CORRECT_TAC MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_EXEC RANDOMBYTES_PLT_SLOT
    randombytes_contract `buf:int32`
    [`buf:int32`; `len:int32`; `returnaddress:int32`]);;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT,
  RV32_LIBC_PLT_TRACE_TAC MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_EXEC RANDOMBYTES_PLT_SLOT
    randombytes_safety_contract RANDOMBYTES_PLT_TRACE `buf:int32`
    [`buf:int32`; `len:int32`; `returnaddress:int32`]);;
