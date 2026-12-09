(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/relative.ml";;
needs "spec/fips202/fips202.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

let rv32_shake256_singleblock_correct_statement outlen =
  vsubst [mk_small_numeral outlen,`outlen:num`]
 `!mf ea el ev. memset_contract mf ea el ev ==>
    !out m (inp:byte list) pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        LENGTH inp < 2 EXP 32 /\
        ALL (nonoverlapping (word_sub stackpointer (word 592),592)) [(out,outlen); (m,LENGTH inp)] /\
        ALLPAIRS nonoverlapping [(out,outlen); (word_sub stackpointer (word 592),592)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_shake256) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; word outlen; m; word(LENGTH inp)] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,LENGTH inp)) s = num_of_bytelist inp)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,outlen)) s = num_of_bytelist(list_of_seq (shake256 inp) outlen))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,outlen); memory :> bytes(word_sub stackpointer (word 592),592)])`;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_shake256_singleblock_correct_statement 32;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_shake256_singleblock_correct_statement 128;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let rv32_shake256_singleblock_full_statement outlen =
  vsubst [mk_small_numeral outlen,`outlen:num`]
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f_events. !e out m (inp:byte list) pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        LENGTH inp < 2 EXP 32 /\
        ALL (nonoverlapping (word_sub stackpointer (word 592),592)) [(out,outlen); (m,LENGTH inp)] /\
        ALLPAIRS nonoverlapping [(out,outlen); (word_sub stackpointer (word 592),592)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_shake256) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; word outlen; m; word(LENGTH inp)] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,LENGTH inp)) s = num_of_bytelist inp /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,outlen)) s = num_of_bytelist(list_of_seq (shake256 inp) outlen) /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events m out (LENGTH inp) pc (word_sub stackpointer (word 592)) returnaddress /\
                     memaccess_inbounds e2
                        [m,LENGTH inp; out,outlen; word_sub stackpointer (word 592),592;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [out,outlen; word_sub stackpointer (word 592),592]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,outlen); memory :> bytes(word_sub stackpointer (word 592),592)])`;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_shake256_singleblock_full_statement 32;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_shake256_singleblock_full_statement 128;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let rv32_shake256_singleblock_safe_statement outlen =
  vsubst [mk_small_numeral outlen,`outlen:num`]
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
    ?f_events. !e out m inlen pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        inlen < 2 EXP 32 /\
        ALL (nonoverlapping (word_sub stackpointer (word 592),592)) [(out,outlen); (m,inlen)] /\
        ALLPAIRS nonoverlapping [(out,outlen); (word_sub stackpointer (word 592),592)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlkem_shake256) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [out; word outlen; m; word inlen] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events m out inlen pc (word_sub stackpointer (word 592)) returnaddress /\
                     memaccess_inbounds e2
                        [m,inlen; out,outlen; word_sub stackpointer (word 592),592;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [out,outlen; word_sub stackpointer (word 592),592]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,outlen); memory :> bytes(word_sub stackpointer (word 592),592)])`;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_shake256_singleblock_safe_statement 32;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_shake256_singleblock_safe_statement 128;;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
