(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,512) (word_sub stackpointer (word 16),16) /\
    ALLPAIRS nonoverlapping [r,512; word_sub stackpointer (word 16),16] [word pc,libmlkem_size; a,352]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_decompress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ read(memory :> bytes(a,352)) s = n /\ read events s = e)
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s =
                     word((3329 * (n DIV 2 EXP (11*j)) MOD 2048 + 1024) DIV 2048)) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc (word_sub stackpointer (word 16)) returnaddress /\
                    memaccess_inbounds e2 [a,352; r,512; word_sub stackpointer (word 16),16] [r,512; word_sub stackpointer (word 16),16]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512); memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,512) (word_sub stackpointer (word 16),16) /\
    ALLPAIRS nonoverlapping [r,512; word_sub stackpointer (word 16),16] [word pc,libmlkem_size; a,352]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_decompress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ read(memory :> bytes(a,352)) s = n)
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s =
                     word((3329 * (n DIV 2 EXP (11*j)) MOD 2048 + 1024) DIV 2048)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512); memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e r a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 returnaddress /\
    aligned 16 stackpointer /\ nonoverlapping (r,512) (word_sub stackpointer (word 16),16) /\
    ALLPAIRS nonoverlapping [r,512; word_sub stackpointer (word 16),16] [word pc,libmlkem_size; a,352]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc+mlkem_poly_decompress_d11) /\ read RA s = returnaddress /\
              read SP s = stackpointer /\ C_ARGUMENTS [r;a] s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc (word_sub stackpointer (word 16)) returnaddress /\
                    memaccess_inbounds e2 [a,352; r,512; word_sub stackpointer (word 16),16] [r,512; word_sub stackpointer (word 16),16]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512); memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_DECOMPRESS_D11_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
