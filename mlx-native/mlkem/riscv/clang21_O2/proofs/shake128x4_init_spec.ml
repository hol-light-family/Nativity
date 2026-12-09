(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* mlkem_shake128x4_init at ELF VA 0x6760 in the same image. The symbol
   has the same instruction and calling convention as mlkem_shake128_init. *)

needs "mlkem/riscv/clang21_O2/proofs/shake128_init_spec.ml";;

let mlkem_native_shake128x4_init_clang21_O2_mc = define_assert_word_list
  "mlkem_native_shake128x4_init_clang21_O2_mc"
  (term_of_bytes (Bytes.of_string "\x67\x80\x00\x00")) [0x00008067];;

let MLKEM_NATIVE_SHAKE128X4_INIT_EQ =
  TRANS mlkem_native_shake128x4_init_clang21_O2_mc
        (SYM mlkem_native_shake128_init_clang21_O2_mc);;

let shake128x4_init_stmt =
  let x4,x1 = dest_eq (concl MLKEM_NATIVE_SHAKE128X4_INIT_EQ) in
  subst [x4,x1];;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
  shake128x4_init_stmt
    MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
  shake128x4_init_stmt
    MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
