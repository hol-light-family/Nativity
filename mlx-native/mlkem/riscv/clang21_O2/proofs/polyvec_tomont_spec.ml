(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_tomont_spec.ml";;

let rv32_polyvec_tomont_params k =
  let symbol = "mlkem" ^ string_of_int(256*k) ^ "_polyvec_tomont" in
  vsubst[mk_small_numeral(layout symbol),`entry:num`; mk_small_numeral(512*k),`size:num`;
         mk_small_numeral(256*k),`n:num`];;

let rv32_polyvec_tomont_full k =
  rv32_polyvec_tomont_params k
 `?f. !e r (x:num->int16) pc mc mf mr sp ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 16 sp /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [r,size;word_sub sp (word 16),16;word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+entry) /\
              read RA s = ra /\ read SP s = sp /\
              C_ARGUMENTS [r] s /\
              (!i. i < n ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i) /\
              read events s = e)
         (\s. read PC s = ra /\
              (!j. j < n ==> let v = read(memory :> bytes16(word_add r (word(2*j)))) s in
                 (ival v == tomont_3329 (ival o x) j) (mod &3329) /\ abs(ival v) <= &3328) /\
              (?es. read events s = APPEND es e /\ es = f r pc (word_sub sp (word 16)) ra /\
                  memaccess_inbounds es [r,size;word_sub sp (word 16),16] [r,size;word_sub sp (word 16),16]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,size); memory :> bytes(word_sub sp (word 16),16)])`;;

let rv32_polyvec_tomont_correct k =
  rv32_polyvec_tomont_params k
 `!r (x:num->int16) pc mc mf mr sp ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 16 sp /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [r,size;word_sub sp (word 16),16;word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+entry) /\
              read RA s = ra /\ read SP s = sp /\
              C_ARGUMENTS [r] s /\
              (!i. i < n ==> read(memory :> bytes16(word_add r (word(2*i)))) s = x i))
         (\s. read PC s = ra /\
              (!j. j < n ==> let v = read(memory :> bytes16(word_add r (word(2*j)))) s in
                 (ival v == tomont_3329 (ival o x) j) (mod &3329) /\ abs(ival v) <= &3328))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,size); memory :> bytes(word_sub sp (word 16),16)])`;;

let rv32_polyvec_tomont_safe k =
  rv32_polyvec_tomont_params k
 `?f. !e r pc mc mf mr sp ra.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 16 sp /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [r,size;word_sub sp (word 16),16;word pc,libmlkem_size]
    ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+entry) /\
              read RA s = ra /\ read SP s = sp /\
              C_ARGUMENTS [r] s /\
              read events s = e)
         (\s. read PC s = ra /\
              (?es. read events s = APPEND es e /\ es = f r pc (word_sub sp (word 16)) ra /\
                  memaccess_inbounds es [r,size;word_sub sp (word 16),16] [r,size;word_sub sp (word 16),16]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,size); memory :> bytes(word_sub sp (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_tomont_full 2;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_tomont_correct 2;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_tomont_safe 2;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_tomont_full 3;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_tomont_correct 3;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_tomont_safe 3;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_polyvec_tomont_full 4;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_polyvec_tomont_correct 4;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_polyvec_tomont_safe 4;;
let MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
