(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/polyvec_invntt_tomont_k4.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,2048); (word_sub stackpointer (word 64),64); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem1024_polyvec_invntt_tomont) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < 1024 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i))
        (\s. read PC s = returnaddress /\
             (!j. j < 4
              ==> !i. i < 256 ==> let zi = read(memory :> bytes16(word_add a (word(512*j+2*i)))) s in
                          (ival zi == inverse_ntt (\n. ival(x(256*j+n))) i) (mod &3329) /\ abs(ival zi) <= &26624))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,2048); memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,2048); (word_sub stackpointer (word 64),64); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem1024_polyvec_invntt_tomont) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < 1024 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i) /\ read events s = e)
        (\s. read PC s = returnaddress /\
             (!j. j < 4
              ==> !i. i < 256 ==> let zi = read(memory :> bytes16(word_add a (word(512*j+2*i)))) s in
                          (ival zi == inverse_ntt (\n. ival(x(256*j+n))) i) (mod &3329) /\ abs(ival zi) <= &26624) /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word 64)) returnaddress /\
                   memaccess_inbounds e2 [a,2048; word(pc+rodata_mlk_zetas),256; word_sub stackpointer (word 64),64]
                                         [a,2048; word_sub stackpointer (word 64),64]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,2048); memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,2048); (word_sub stackpointer (word 64),64); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem1024_polyvec_invntt_tomont) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\ read events s = e)
        (\s. read PC s = returnaddress /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word 64)) returnaddress /\
                   memaccess_inbounds e2 [a,2048; word(pc+rodata_mlk_zetas),256; word_sub stackpointer (word 64),64]
                                         [a,2048; word_sub stackpointer (word 64),64]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,2048); memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
