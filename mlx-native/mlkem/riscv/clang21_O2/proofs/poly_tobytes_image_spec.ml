(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_tobytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/image_code.ml";;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!r a (l:int16 list) pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,384)) [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word (pc + mlkem_poly_tobytes) /\
              read RA s = returnaddress /\
              C_ARGUMENTS [r;a] s /\
              read (memory :> bytes(a,512)) s = num_of_wordlist l)
         (\s. read PC s = returnaddress /\
              (LENGTH l = 256 /\ ALL (\x. val x < 4096) l
               ==> read (memory :> bytes(r,384)) s =
                   num_of_wordlist (MAP word_zx l:(12 word)list)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e r a pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,384)) [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word (pc + mlkem_poly_tobytes) /\
              read RA s = returnaddress /\
              C_ARGUMENTS [r;a] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc returnaddress /\
                    memaccess_inbounds e2 [a,512; r,384] [r,384]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e r a (l:int16 list) pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,384)) [word pc,libmlkem_size; a,512]
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word (pc + mlkem_poly_tobytes) /\
              read RA s = returnaddress /\
              C_ARGUMENTS [r;a] s /\
              read (memory :> bytes(a,512)) s = num_of_wordlist l /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (LENGTH l = 256 /\ ALL (\x. val x < 4096) l
               ==> read (memory :> bytes(r,384)) s =
                   num_of_wordlist (MAP word_zx l:(12 word)list)) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc returnaddress /\
                    memaccess_inbounds e2 [a,512; r,384] [r,384]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
