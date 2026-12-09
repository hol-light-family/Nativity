(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "lib/riscv/libc_plt.ml";;

let MEMCPY_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_memcpy + 8192))) (word 160):int32 =
   word(pc + got_memcpy)`);;

let MEMCPY_PLT_TRACE =
 `\pc dst src len ra.
    APPEND (external_events (dst:int32) (src:int32) (len:int32) (ra:int32))
      [EventJump (word(pc + (plt_memcpy + 8)),f:int32,T);
       EventLoad (word(pc + got_memcpy),4)]`;;
