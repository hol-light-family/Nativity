(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/lib/memcpy32.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "lib/riscv/libc_plt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_rule.ml";;

let RV32_MEMCPY32_AT_PLT_STMT =
 `!ret f ea el ev.
    memcpy32_at_contract ret f ea el ev ==>
    ?f_events.
      !e pc dst src len x returnaddress.
        returnaddress = ret /\ len = word 32 /\ aligned 4 (word pc:int32) /\ aligned 4 f /\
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

let rv32_memcpy32_return_site = new_definition
 `rv32_memcpy32_return_site (ret:int32) (len:int32) (ra:int32) <=> ra=ret /\ len=word 32`;;

let RV32_MEMCPY32_RETURN_SITE_STMT =
 `!ret ra len P. ra=ret /\ len=word 32 /\ P <=> rv32_memcpy32_return_site ret len ra /\ P`;;

let RV32_MEMCPY32_RETURN_SITE = assume_spec RV32_MEMCPY32_RETURN_SITE_STMT;;

let RV32_MEMCPY32_AT_PLT = assume_spec RV32_MEMCPY32_AT_PLT_STMT;;
