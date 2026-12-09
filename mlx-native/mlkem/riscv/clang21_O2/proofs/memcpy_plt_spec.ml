(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/memcpy_plt.ml";;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!f ea el ev.
    memcpy_contract f ea el ev ==>
      !pc dst src len x returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memcpy) /\
                  read (memory :> bytes32(word(pc + got_memcpy))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(dst,val len)) s = x)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `!f ea el ev.
    memcpy_safety_contract f ea el ev ==>
    ?f_events.
      !e pc dst src len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memcpy) /\
                  read (memory :> bytes32(word(pc + got_memcpy))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc dst src len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; src,val len; ea,el; word(pc + got_memcpy),4]
                          [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `!f ea el ev.
    memcpy_full_contract f ea el ev ==>
    ?f_events.
      !e pc dst src len x returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memcpy) /\
                  read (memory :> bytes32(word(pc + got_memcpy))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(dst,val len)) s = x /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc dst src len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; src,val len; ea,el; word(pc + got_memcpy),4]
                          [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;
