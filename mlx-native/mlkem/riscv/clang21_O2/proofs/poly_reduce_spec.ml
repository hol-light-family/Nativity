(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* In-place reduction of all 256 signed coefficients, including negative
   inputs. pc denotes the routine's entry in the RV32IM code. *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/poly_reduce.ml";;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT_STMT =
 `!a x pc.
    aligned 2 a /\
    nonoverlapping (word pc,104) (a,512)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc /\
              read PC s = word pc /\
              C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j))
         (\s. read PC s = word(pc + 100) /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329))
         (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!a x pc returnaddress.
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,104) (a,512)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j))
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a pc returnaddress.
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,104) (a,512)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc returnaddress /\
                    memaccess_inbounds e2 [a,512] [a,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `?f_events. !e a x pc returnaddress.
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,104) (a,512)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc returnaddress /\
                    memaccess_inbounds e2 [a,512] [a,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SUBROUTINE_FULL_STMT;;
