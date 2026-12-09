(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e r b x y pc mc mf mr returnaddress.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; b,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_sub) /\ read RA s = returnaddress /\
              C_ARGUMENTS [r;b] s /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
              (!j. j<256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j) /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_sub (x j) (y j)) /\
              (?e2. read events s = APPEND e2 e /\ e2 = f_events b r pc returnaddress /\
                    memaccess_inbounds e2 [b,512;r,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r b x y pc mc mf mr returnaddress.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; b,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_sub) /\ read RA s = returnaddress /\
              C_ARGUMENTS [r;b] s /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = x j) /\
              (!j. j<256 ==> read(memory :> bytes16(word_add b (word(2*j)))) s = y j))
         (\s. read PC s = returnaddress /\
              (!j. j<256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = word_sub (x j) (y j)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e r b pc mc mf mr returnaddress.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 2 b /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; b,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_poly_sub) /\ read RA s = returnaddress /\
              C_ARGUMENTS [r;b] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\ e2 = f_events b r pc returnaddress /\
                    memaccess_inbounds e2 [b,512;r,512] [r,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
