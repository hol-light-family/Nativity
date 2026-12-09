(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc.ml";;
needs "lib/riscv/libc_plt.ml";;

let rv32_randombytes_plt_correct_stmt code base entry slot =
  vsubst [code,`code:byte list`;base,`base:num`;entry,`entry:num`;slot,`slot:num`]
 `!f ea el ev.
    randombytes_contract f ea el ev ==>
      !pc buf len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + base))
                    (code:byte list) /\
                  read PC s = word(pc + entry) /\
                  read (memory :> bytes32(word(pc + slot))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

let rv32_randombytes_plt_safe_stmt code base entry slot =
  vsubst [code,`code:byte list`;base,`base:num`;entry,`entry:num`;slot,`slot:num`]
 `!f ea el ev.
    randombytes_safety_contract f ea el ev ==>
    ?f_events.
      !e pc buf len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + base))
                    (code:byte list) /\
                  read PC s = word(pc + entry) /\
                  read (memory :> bytes32(word(pc + slot))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc buf len returnaddress /\
                        memaccess_inbounds e2
                          [buf,val len; ea,el; word(pc + slot),4] [buf,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

let rv32_randombytes_plt_trace entry slot =
  vsubst [entry,`entry:num`;slot,`slot:num`]
   `\pc buf len ra.
        APPEND (external_events (buf:int32) (len:int32) (ra:int32))
          [EventJump (word(pc + (entry + 8)),f:int32,T); EventLoad (word(pc + slot),4)]`;;
