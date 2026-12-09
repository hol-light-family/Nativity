(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_chknorm_spec.ml";;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e a b x pc returnaddress addr_memcpy addr_memset addr_randombytes.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + mldsa_poly_chknorm) /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j) /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read A0 s = mld_poly_chknorm x b /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] []))
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a b x pc returnaddress addr_memcpy addr_memset addr_randombytes.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + mldsa_poly_chknorm) /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j))
          (\s. read PC s = returnaddress /\
               read A0 s = mld_poly_chknorm x b)
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a b pc returnaddress addr_memcpy addr_memset addr_randombytes.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + mldsa_poly_chknorm) /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] []))
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
