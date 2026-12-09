(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/memset_plt.ml";;

(* The call starts at the PLT entry, after the caller's jump. The segment
   and GOT word can be recovered separately after stack writes. The
   external region and the GOT slot are both readable, and only the
   destination is writable. *)

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!f ea el ev.
    memset_contract f ea el ev ==>
      !pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memset) /\
                  read (memory :> bytes32(word(pc + got_memset))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; c; len] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress /\
                  (!i. i < val len
                       ==> read (memory :> bytes8(word_add dst (word i))) s =
                           word_zx c))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `!f ea el ev.
    memset_safety_contract f ea el ev ==>
    ?f_events.
      !e pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memset) /\
                  read (memory :> bytes32(word(pc + got_memset))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; c; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc dst c len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; ea,el; word(pc + got_memset),4] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `!f ea el ev.
    memset_full_contract f ea el ev ==>
    ?f_events.
      !e pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mlkem_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_memset) /\
                  read (memory :> bytes32(word(pc + got_memset))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; c; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (!i. i < val len
                       ==> read (memory :> bytes8(word_add dst (word i))) s =
                           word_zx c) /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc dst c len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; ea,el; word(pc + got_memset),4] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;
