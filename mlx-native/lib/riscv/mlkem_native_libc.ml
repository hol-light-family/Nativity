(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Contracts for the external functions called by the RV32IM binaries of     *)
(* mlkem-native and mldsa-native, as lib/arm/mlkem_native_libc.ml states     *)
(* them for AArch64.                                                         *)
(*                                                                           *)
(* The binaries call the C library functions memset and memcpy and the       *)
(* function randombytes through their PLT and GOT (see                       *)
(* mlkem/riscv/README.md). Their code is not part of the image, so their     *)
(* behaviour is assumed, as a contract for each of them. A contract states   *)
(* the behaviour of the function at an address f (which a caller reads from  *)
(* the GOT) in any state where some region (ea,el) of memory, containing its *)
(* code and any data it uses, has fixed contents ev; the callers require     *)
(* that region not to overlap anything they write, so that it is unchanged   *)
(* when they call the function. The functions may change the registers that  *)
(* the RV32 psABI allows them to (MAYCHANGE_REGS_PERMITTED_BY_ABI), but no   *)
(* memory except their outputs; in particular they are assumed not to use    *)
(* the stack. memset sets each of the len bytes at dst to the low byte of c, *)
(* memcpy copies the len bytes at src to dst, which must not overlap, and    *)
(* randombytes writes len bytes at buf, with no assumption about their       *)
(* values, and returns a status in A0, again with no assumption about it.    *)
(*                                                                           *)
(* Unlike the AArch64 contracts, these assume two things that the RV32 psABI *)
(* gives a callee: the return address is 4-byte aligned (without compressed  *)
(* instructions, a jump to another address has no defined result in the      *)
(* model of RV32IM) and SP is 16-byte aligned at the call.                   *)
(*                                                                           *)
(* The contracts for constant time and memory safety, used in the proofs of  *)
(* the corresponding properties of the callers, state that the events of a   *)
(* call depend only on its arguments, apart from the data, and that it only  *)
(* reads its arguments and the region (ea,el) and only writes its outputs.   *)
(* The contracts that state both at once are in                              *)
(* lib/riscv/mlkem_native_libc_full.ml.                                      *)
(* ========================================================================= *)
(* ========================================================================= *)

needs "lib/riscv/full.ml";;

(* ------------------------------------------------------------------------- *)
(* The contracts for correctness.                                            *)
(* ------------------------------------------------------------------------- *)

let memset_contract = new_definition
 `memset_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
      !dst c len returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. read PC s = f /\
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

let memcpy_contract = new_definition
 `memcpy_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
      !dst src len x returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(dst,val len)) s = x)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let randombytes_contract = new_definition
 `randombytes_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
      !buf len returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev)
             (\s. read PC s = returnaddress)
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

(* ------------------------------------------------------------------------- *)
(* The contracts for constant time and memory safety.                        *)
(* ------------------------------------------------------------------------- *)

let memset_safety_contract = new_definition
 `memset_safety_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
    ?f_events.
      !e dst c len returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; c; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events dst c len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; ea,el] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let memcpy_safety_contract = new_definition
 `memcpy_safety_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
    ?f_events.
      !e dst src len returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events dst src len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; src,val len; ea,el] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let randombytes_safety_contract = new_definition
 `randombytes_safety_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
    ?f_events.
      !e buf len returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (buf,val len) (ea,el)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [buf; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events buf len returnaddress /\
                        memaccess_inbounds e2
                          [buf,val len; ea,el] [buf,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(buf,val len)])`;;

(* ------------------------------------------------------------------------- *)
(* The safety contract of randombytes implies its correctness contract,      *)
(* which says nothing about the bytes it writes.                             *)
(* ------------------------------------------------------------------------- *)

let RANDOMBYTES_SAFETY_CONTRACT = prove
 (`!f ea el ev. randombytes_safety_contract f ea el ev
                ==> randombytes_contract f ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[randombytes_safety_contract; randombytes_contract] THEN
  DISCH_THEN RISCV_CORRECT_OF_FULL_TAC);;
