(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f. !e r (x:num->int16) pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 ra /\
    nonoverlapping (r,512) (word pc,libmlkem_size)
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_tomont) /\
              read RA s = ra /\
              C_ARGUMENTS [r] s /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i) /\
              read events s = e)
         (\s. read PC s = ra /\
              (!j. j < 256 ==> let v = read(memory :> bytes16(word_add r (word(2*j)))) s in
                 (ival v == tomont_3329 (ival o x) j) (mod &3329) /\ abs(ival v) <= &3328) /\
              (?es. read events s = APPEND es e /\ es = f r pc ra /\
                  memaccess_inbounds es [r,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r (x:num->int16) pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 ra /\
    nonoverlapping (r,512) (word pc,libmlkem_size)
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_tomont) /\
              read RA s = ra /\
              C_ARGUMENTS [r] s /\
              (!i. i < 256 ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i))
         (\s. read PC s = ra /\
              (!j. j < 256 ==> let v = read(memory :> bytes16(word_add r (word(2*j)))) s in
                 (ival v == tomont_3329 (ival o x) j) (mod &3329) /\ abs(ival v) <= &3328))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f. !e r pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 ra /\
    nonoverlapping (r,512) (word pc,libmlkem_size)
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_tomont) /\
              read RA s = ra /\
              C_ARGUMENTS [r] s /\
              read events s = e)
         (\s. read PC s = ra /\
              (?es. read events s = APPEND es e /\ es = f r pc ra /\
                  memaccess_inbounds es [r,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
