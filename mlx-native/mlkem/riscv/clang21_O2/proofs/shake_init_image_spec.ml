(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake128_init_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake128x4_init_spec.ml";;

(* Both leaves return immediately. Their ELF entry addresses differ. Each
   image-code theorem checks the bytes at its own symbol before the lift. *)

let shake_init_image_statements symbol =
  let at_entry = subst [mk_small_numeral(layout symbol),`entry_offset:num`] in
  at_entry
   `!st pc returnaddress addr_memcpy addr_memset addr_randombytes.
     aligned libmlkem_align (word pc:int32) /\
     pc + libmlkem_size <= 2 EXP 32 /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mlkem_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + entry_offset) /\
               read RA s = returnaddress /\ C_ARGUMENTS [st] s)
          (\s. read PC s = returnaddress)
          MAYCHANGE_REGS_PERMITTED_BY_ABI`,
  at_entry
   `?f_events. !e st pc returnaddress addr_memcpy addr_memset addr_randombytes.
     aligned libmlkem_align (word pc:int32) /\
     pc + libmlkem_size <= 2 EXP 32 /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mlkem_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + entry_offset) /\
               read RA s = returnaddress /\ C_ARGUMENTS [st] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events pc returnaddress /\
                     memaccess_inbounds e2 [] []))
          MAYCHANGE_REGS_PERMITTED_BY_ABI`;;

let _,MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_CODE =
  MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES "mlkem_shake128_init"
    mlkem_native_shake128_init_clang21_O2_mc;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  shake_init_image_statements "mlkem_shake128_init";;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let _,MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_CODE =
  MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES "mlkem_shake128x4_init"
    mlkem_native_shake128x4_init_clang21_O2_mc;;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  shake_init_image_statements "mlkem_shake128x4_init";;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE128X4_INIT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
