(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* mlkem_shake128_init at ELF VA 0x62f4 in the multilevel Clang 21 -O2
   image. The context is first written by absorb_once. Here pc is the
   address of the four-byte function. RV32IM requires an aligned target
   for its return through RA. *)

needs "lib/riscv/relative.ml";;

let mlkem_native_shake128_init_clang21_O2_mc = define_assert_word_list
  "mlkem_native_shake128_init_clang21_O2_mc"
  (term_of_bytes (Bytes.of_string "\x67\x80\x00\x00")) [0x00008067];;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE mlkem_native_shake128_init_clang21_O2_mc;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!st pc returnaddress.
    aligned 4 returnaddress
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                mlkem_native_shake128_init_clang21_O2_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [st] s)
         (\s. read PC s = returnaddress)
         MAYCHANGE_REGS_PERMITTED_BY_ABI`;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `?f_events. !e st pc returnaddress.
    aligned 4 returnaddress
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                mlkem_native_shake128_init_clang21_O2_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [st] s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              ?e2. read events s = APPEND e2 e /\
                   e2 = f_events pc returnaddress /\
                   memaccess_inbounds e2 [] [])
         MAYCHANGE_REGS_PERMITTED_BY_ABI`;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
