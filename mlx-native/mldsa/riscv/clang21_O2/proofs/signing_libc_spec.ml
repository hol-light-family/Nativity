(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "lib/riscv/mlkem_native_libc.ml";;

needs "lib/riscv/mlkem_native_libc_full.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

(* Apply this rule to a specialized PLT call to take its instruction bytes
   and resolved function address from the four relocated PT_LOADs. *)

let MLDSA_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE entry slot_offset got =
  let target = rhs(rand(concl(SPEC_ALL got))) in
  let args = [`pc:num`; `addr_memcpy:num`; `addr_memset:num`;
              `addr_randombytes:num`] in
  prove
 (list_mk_forall(args, vsubst [entry,`entry:num`; slot_offset,`slot:num`; target,`f:int32`]
   `!P Q C.
     aligned 4 (word pc:int32) /\
     ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1))
              rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc + entry) /\
            read (memory :> bytes32(word(pc + slot))) s = f /\ P s) Q C
     ==> ensures riscv
           (\s. ALL (\(a,bs). bytes_loaded s a bs)
                  (rv32im_mldsa_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
                read PC s = word(pc + entry) /\ P s) Q C`),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_PRECONDITION_THM)) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;
                got; ALIGNED_WORD]);;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_IMAGE_CALL  = assuming_proofs (fun () ->
  MLDSA_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE
    `plt_memset:num` `got_memset:num` MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET);;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!f ea el ev.
    memset_contract f ea el ev ==>
      !pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `!f ea el ev.
    memset_safety_contract f ea el ev ==>
    ?f_events.
      !e pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `!f ea el ev.
    memset_full_contract f ea el ev ==>
    ?f_events.
      !e pc dst c len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_IMAGE_CALL  = assuming_proofs (fun () ->
  MLDSA_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE
    `plt_memcpy:num` `got_memcpy:num` MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY);;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!f ea el ev.
    memcpy_contract f ea el ev ==>
      !pc dst src len x returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `!f ea el ev.
    memcpy_safety_contract f ea el ev ==>
    ?f_events.
      !e pc dst src len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `!f ea el ev.
    memcpy_full_contract f ea el ev ==>
    ?f_events.
      !e pc dst src len x returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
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

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_IMAGE_CALL  = assuming_proofs (fun () ->
  MLDSA_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE
    `plt_randombytes:num` `got_randombytes:num` MLDSA_NATIVE_CLANG21_O2_GOT_RANDOMBYTES);;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!f ea el ev.
    randombytes_contract f ea el ev ==>
      !pc buf len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_randombytes) /\
                  read (memory :> bytes32(word(pc + got_randombytes))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `!f ea el ev.
    randombytes_safety_contract f ea el ev ==>
    ?f_events.
      !e pc buf len returnaddress.
        aligned 4 (word pc:int32) /\ aligned 4 f /\
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word(pc + load1))
                    rv32im_mldsa_multilevel_O2_load1 /\
                  read PC s = word(pc + plt_randombytes) /\
                  read (memory :> bytes32(word(pc + got_randombytes))) s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events pc buf len returnaddress /\
                        memaccess_inbounds e2
                          [buf,val len; ea,el; word(pc + got_randombytes),4] [buf,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

needs "lib/riscv/libc_plt.ml";;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_EXEC =
  MLDSA_SIGNING_EXEC "plt_memset" (layout_range "plt_memset");;

let MLDSA_MEMSET_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_memset + 8192))) (word 336):int32 =
   word(pc + got_memset)`);;

let MLDSA_MEMSET_PLT_TRACE =
 `\pc dst c len ra.
    APPEND (external_events (dst:int32) (c:int32) (len:int32) (ra:int32))
      [EventJump (word(pc + (plt_memset + 8)),f:int32,T);
       EventLoad (word(pc + got_memset),4)]`;;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC =
  MLDSA_SIGNING_EXEC "plt_memcpy" (layout_range "plt_memcpy");;

let MLDSA_MEMCPY_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_memcpy + 8192))) (word 324):int32 =
   word(pc + got_memcpy)`);;

let MLDSA_MEMCPY_PLT_TRACE =
 `\pc dst src len ra.
    APPEND (external_events (dst:int32) (src:int32) (len:int32) (ra:int32))
      [EventJump (word(pc + (plt_memcpy + 8)),f:int32,T);
       EventLoad (word(pc + got_memcpy),4)]`;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_EXEC =
  MLDSA_SIGNING_EXEC "plt_randombytes" (layout_range "plt_randombytes");;

let MLDSA_RANDOMBYTES_PLT_SLOT = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) (WORD_RULE
 `word_add (word(pc + (plt_randombytes + 8192))) (word 312):int32 =
   word(pc + got_randombytes)`);;

let MLDSA_RANDOMBYTES_PLT_TRACE =
 `\pc buf len ra.
    APPEND (external_events (buf:int32) (len:int32) (ra:int32))
      [EventJump (word(pc + (plt_randombytes + 8)),f:int32,T);
       EventLoad (word(pc + got_randombytes),4)]`;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
