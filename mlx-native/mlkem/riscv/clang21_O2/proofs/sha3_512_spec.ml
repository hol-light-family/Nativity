(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/relative.ml";;
needs "spec/fips202/fips202.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!mf ea el ev. memset_contract mf ea el ev ==>
    !out m (inp:byte list) pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        LENGTH inp < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(out,64); (m,LENGTH inp); (word_sub stackpointer (word 544),544)] /\
        ALLPAIRS nonoverlapping [(out,64); (word_sub stackpointer (word 544),544)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_sha3_512) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; m; word(LENGTH inp)] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,LENGTH inp)) s = num_of_bytelist inp)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,64)) s = num_of_bytelist(sha3_512 inp))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,64); memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f_events. !e out m (inp:byte list) pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        LENGTH inp < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(out,64); (m,LENGTH inp); (word_sub stackpointer (word 544),544)] /\
        ALLPAIRS nonoverlapping [(out,64); (word_sub stackpointer (word 544),544)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_sha3_512) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; m; word(LENGTH inp)] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,LENGTH inp)) s = num_of_bytelist inp /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,64)) s = num_of_bytelist(sha3_512 inp) /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events m out (LENGTH inp) pc (word_sub stackpointer (word 544)) returnaddress /\
                     memaccess_inbounds e2
                        [m,LENGTH inp; out,64; word_sub stackpointer (word 544),544;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [out,64; word_sub stackpointer (word 544),544]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,64); memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
    ?f_events. !e out m inlen pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        inlen < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(out,64); (m,inlen); (word_sub stackpointer (word 544),544)] /\
        ALLPAIRS nonoverlapping [(out,64); (word_sub stackpointer (word 544),544)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_sha3_512) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; m; word inlen] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events m out inlen pc (word_sub stackpointer (word 544)) returnaddress /\
                     memaccess_inbounds e2
                        [m,inlen; out,64; word_sub stackpointer (word 544),544;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [out,64; word_sub stackpointer (word 544),544]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,64); memory :> bytes(word_sub stackpointer (word 544),544)])`;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
