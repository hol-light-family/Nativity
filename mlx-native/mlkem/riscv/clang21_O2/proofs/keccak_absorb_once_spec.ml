(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/relative.ml";;
needs "spec/fips202/fips202.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

needs "mlkem/riscv/lib/keccak_absorb_state.ml";;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!mf ea el ev. memset_contract mf ea el ev ==>
    !st r m mlen p M pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        aligned 4 st /\ 0 < r /\ r <= 200 /\ p < 128 /\ mlen < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(st,200); (m,mlen); (word_sub stackpointer (word 320),320)] /\
        ALLPAIRS nonoverlapping [(st,200); (word_sub stackpointer (word 320),320)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlk_keccak_absorb_once) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [st; word r; m; word mlen; word p] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,mlen)) s = M)
             (\s. read PC s = returnaddress /\
                  read (memory :> wbytes st) s = keccak_absorb_once_state r p mlen M)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,200); memory :> bytes(word_sub stackpointer (word 320),320)])`;;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f_events. !e st r m mlen p M pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        aligned 4 st /\ 0 < r /\ r <= 200 /\ p < 128 /\ mlen < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(st,200); (m,mlen); (word_sub stackpointer (word 320),320)] /\
        ALLPAIRS nonoverlapping [(st,200); (word_sub stackpointer (word 320),320)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlk_keccak_absorb_once) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [st; word r; m; word mlen; word p] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(m,mlen)) s = M /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> wbytes st) s = keccak_absorb_once_state r p mlen M /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events st r m mlen p pc (word_sub stackpointer (word 320)) returnaddress /\
                     memaccess_inbounds e2
                        [m,mlen; st,200; word_sub stackpointer (word 320),320;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [st,200; word_sub stackpointer (word 320),320]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,200); memory :> bytes(word_sub stackpointer (word 320),320)])`;;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
    ?f_events. !e st r m mlen p pc addr_memcpy addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
        aligned 4 st /\ 0 < r /\ r <= 200 /\ p < 128 /\ mlen < 2 EXP 32 /\
        PAIRWISE nonoverlapping [(st,200); (m,mlen); (word_sub stackpointer (word 320),320)] /\
        ALLPAIRS nonoverlapping [(st,200); (word_sub stackpointer (word 320),320)]
                                [(word pc,libmlkem_size); (ea,el)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
                  read PC s = word(pc + mlk_keccak_absorb_once) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [st; word r; m; word mlen; word p] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events st r m mlen p pc (word_sub stackpointer (word 320)) returnaddress /\
                     memaccess_inbounds e2
                        [m,mlen; st,200; word_sub stackpointer (word 320),320;
                         word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                        [st,200; word_sub stackpointer (word 320),320]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(st,200); memory :> bytes(word_sub stackpointer (word 320),320)])`;;

let MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
