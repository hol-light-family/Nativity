(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/relative.ml";;
needs "spec/fips202/fips202.ml";;
needs "riscv/proofs/consttime.ml";;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!a d off len (S:1600 word) pc addr_memcpy addr_memset addr_randombytes returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 4 returnaddress /\
        off + len <= 200 /\ nonoverlapping (d,len) (a,200) /\
        nonoverlapping (d,len) (word pc,libmlkem_size)
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word(pc + mlkem_keccakf1600_extract_bytes) /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [a; d; word off; word len] s /\
                  read (memory :> wbytes a) s = S)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(d,len)) s = val S DIV 2 EXP (8 * off) MOD 2 EXP (8 * len))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(d,len)])`;;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e a d off len (S:1600 word) pc addr_memcpy addr_memset addr_randombytes returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 4 returnaddress /\
        off + len <= 200 /\ nonoverlapping (d,len) (a,200) /\
        nonoverlapping (d,len) (word pc,libmlkem_size)
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word(pc + mlkem_keccakf1600_extract_bytes) /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [a; d; word off; word len] s /\
                  read (memory :> wbytes a) s = S /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(d,len)) s = val S DIV 2 EXP (8 * off) MOD 2 EXP (8 * len) /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a d off len pc returnaddress /\
                     memaccess_inbounds e2
                        [word_add a (word off),len; d,len]
                        [d,len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(d,len)])`;;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a d off len pc addr_memcpy addr_memset addr_randombytes returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 4 returnaddress /\
        off + len <= 200 /\ nonoverlapping (d,len) (a,200) /\
        nonoverlapping (d,len) (word pc,libmlkem_size)
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word(pc + mlkem_keccakf1600_extract_bytes) /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [a; d; word off; word len] s /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a d off len pc returnaddress /\
                     memaccess_inbounds e2
                        [word_add a (word off),len; d,len]
                        [d,len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(d,len)])`;;

let MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
