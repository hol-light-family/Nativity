(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e r a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,352) (word_sub stackpointer (word 32),32) /\
    ALLPAIRS nonoverlapping [r,352; word_sub stackpointer (word 32),32] [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_compress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ (!i. i<256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i) /\ read events s = e)
         (\s. read PC s = returnaddress /\
              ((!i. i<256 ==> val(x i)<3329) ==> read(memory :> bytes(r,352)) s =
                 nsum {i | i<256} (\i. ((4096*val(x i)+3329) DIV 6658) MOD 2048 * 2 EXP (11*i))) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc (word_sub stackpointer (word 32)) returnaddress /\
                    memaccess_inbounds e2 [a,512; r,352; word_sub stackpointer (word 32),32] [r,352; word_sub stackpointer (word 32),32]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,352); memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,352) (word_sub stackpointer (word 32),32) /\
    ALLPAIRS nonoverlapping [r,352; word_sub stackpointer (word 32),32] [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_compress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ (!i. i<256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i))
         (\s. read PC s = returnaddress /\
              ((!i. i<256 ==> val(x i)<3329) ==> read(memory :> bytes(r,352)) s =
                 nsum {i | i<256} (\i. ((4096*val(x i)+3329) DIV 6658) MOD 2048 * 2 EXP (11*i))))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,352); memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e r a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,352) (word_sub stackpointer (word 32),32) /\
    ALLPAIRS nonoverlapping [r,352; word_sub stackpointer (word 32),32] [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_compress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc (word_sub stackpointer (word 32)) returnaddress /\
                    memaccess_inbounds e2 [a,512; r,352; word_sub stackpointer (word 32),32] [r,352; word_sub stackpointer (word 32),32]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,352); memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_COMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
