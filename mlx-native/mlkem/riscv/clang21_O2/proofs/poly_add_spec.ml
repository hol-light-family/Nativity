(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f. !e r b (x:num->int16) (y:num->int16) pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 ra /\
    ALL (nonoverlapping (r,512)) [b,512; word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_add) /\
              read RA s = ra /\
              C_ARGUMENTS [r;b] s /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i) /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(2*i)))) s = y i) /\
              read events s = e)
         (\s. read PC s = ra /\
              (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_add (x j) (y j)) /\
              (?es. read events s = APPEND es e /\ es = f r b pc ra /\
                  memaccess_inbounds es [r,512;b,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r b (x:num->int16) (y:num->int16) pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 ra /\
    ALL (nonoverlapping (r,512)) [b,512; word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_add) /\
              read RA s = ra /\
              C_ARGUMENTS [r;b] s /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i) /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add b (word(2*i)))) s = y i))
         (\s. read PC s = ra /\
              (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_add (x j) (y j)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f. !e r b pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 ra /\
    ALL (nonoverlapping (r,512)) [b,512; word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_add) /\
              read RA s = ra /\
              C_ARGUMENTS [r;b] s /\
              read events s = e)
         (\s. read PC s = ra /\
              (?es. read events s = APPEND es e /\ es = f r b pc ra /\
                  memaccess_inbounds es [r,512;b,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
