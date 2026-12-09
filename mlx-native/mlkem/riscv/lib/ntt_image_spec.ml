(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;

let rv32_ntt_image_correct_stmt image =
  vsubst[image,mk_var("MLKEM_IMAGE",type_of image)]
 `!a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,512); (word_sub stackpointer (word 32),32); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               ((MLKEM_IMAGE:num->num->num->num->(int32#byte list)list) pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem_poly_ntt) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i))
        (\s. read PC s = returnaddress /\
             ((!i. i < 256 ==> abs(ival(x i)) <= &8191)
              ==> !i. i < 256 ==> let zi = read(memory :> bytes16(word_add a (word(2*i)))) s in
                          (ival zi == forward_ntt (ival o x) i) (mod &3329) /\ abs(ival zi) <= &23594))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,512); memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let rv32_ntt_image_full_stmt image =
  vsubst[image,mk_var("MLKEM_IMAGE",type_of image)]
 `?f_events. !e a (x:num->int16) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,512); (word_sub stackpointer (word 32),32); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               ((MLKEM_IMAGE:num->num->num->num->(int32#byte list)list) pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem_poly_ntt) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < 256 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i) /\ read events s = e)
        (\s. read PC s = returnaddress /\
             ((!i. i < 256 ==> abs(ival(x i)) <= &8191)
              ==> !i. i < 256 ==> let zi = read(memory :> bytes16(word_add a (word(2*i)))) s in
                          (ival zi == forward_ntt (ival o x) i) (mod &3329) /\ abs(ival zi) <= &23594) /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word 32)) returnaddress /\
                   memaccess_inbounds e2 [a,512; word(pc+rodata_mlk_zetas),256; word_sub stackpointer (word 32),32]
                                         [a,512; word_sub stackpointer (word 32),32]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,512); memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let rv32_ntt_image_safe_stmt image =
  vsubst[image,mk_var("MLKEM_IMAGE",type_of image)]
 `?f_events. !e a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
    PAIRWISE nonoverlapping [(a,512); (word_sub stackpointer (word 32),32); (word pc,libmlkem_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               ((MLKEM_IMAGE:num->num->num->num->(int32#byte list)list) pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+mlkem_poly_ntt) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\ read events s = e)
        (\s. read PC s = returnaddress /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word 32)) returnaddress /\
                   memaccess_inbounds e2 [a,512; word(pc+rodata_mlk_zetas),256; word_sub stackpointer (word 32),32]
                                         [a,512; word_sub stackpointer (word 32),32]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,512); memory :> bytes(word_sub stackpointer (word 32),32)])`;;
