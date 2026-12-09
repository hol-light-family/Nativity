(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_SEGMENT_CODE,
    MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_CODE =
  MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES "mlkem_poly_reduce"
    rv32im_mlkem_multilevel_O2_mlkem_poly_reduce_mc;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a x pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,libmlkem_size) (a,512)
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc + mlkem_poly_reduce) /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j))
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,libmlkem_size) (a,512)
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc + mlkem_poly_reduce) /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc returnaddress /\
                    memaccess_inbounds e2 [a,512] [a,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e a x pc returnaddress addr_memcpy addr_memset addr_randombytes.
    aligned libmlkem_align (word pc:int32) /\
    pc + libmlkem_size <= 2 EXP 32 /\
    aligned 2 a /\ aligned 4 returnaddress /\
    nonoverlapping (word pc,libmlkem_size) (a,512)
    ==> ensures riscv
         (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
              read PC s = word(pc + mlkem_poly_reduce) /\ read RA s = returnaddress /\
              C_ARGUMENTS [a] s /\
              (!j. j < 256 ==> read (memory :> bytes16
                     (word_add a (word(2 * j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (!j. j < 256 ==> ival(read (memory :> bytes16
                     (word_add a (word(2 * j)))) s) = ival(x j) rem &3329) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a pc returnaddress /\
                    memaccess_inbounds e2 [a,512] [a,512]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,512)])`;;

let MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
