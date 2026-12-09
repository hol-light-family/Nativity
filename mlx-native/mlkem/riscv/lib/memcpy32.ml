(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The behaviour of memcpy at one 32-byte call, identified by its return     *)
(* address, as the proofs of memory safety and constant time use it.         *)
(*                                                                           *)
(* clang copies the 32-byte matrix seed with memcpy before the matrix is     *)
(* sampled. The events of the sampling depend on the copied bytes, so the    *)
(* proofs of safety need the bytes that memcpy writes as well as its events: *)
(* the full contract memcpy_full_contract of lib/riscv/                      *)
(* mlkem_native_libc_full.ml. Inside the proofs, memcpy32_at_contract        *)
(* restricts it to the call with return address ret, and MEMCPY32_AT_OF_FULL *)
(* derives it from memcpy_full_contract. No statement of a function of the   *)
(* binary assumes memcpy32_at_contract.                                      *)
(* ========================================================================= *)

needs "lib/riscv/mlkem_native_libc_full.ml";;

let memcpy32_at_contract = new_definition
 `memcpy32_at_contract (ret:int32) (f:int32) (ea:int32) (el:num) (ev:num) <=>
    ?f_events.
      !e dst src len x returnaddress.
        returnaddress = ret /\ len = word 32 /\ aligned 4 returnaddress /\
        nonoverlapping (dst,val len) (ea,el) /\
        nonoverlapping (dst,val len) (src,val len)
        ==> ensures riscv
             (\s. read PC s = f /\
                  read RA s = returnaddress /\
                  aligned 16 (read SP s) /\
                  C_ARGUMENTS [dst; src; len] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(src,val len)) s = x /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(dst,val len)) s = x /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events dst src len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; src,val len; ea,el] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let MEMCPY32_AT_OF_FULL = prove
 (`!ret f ea el ev.
     memcpy_full_contract f ea el ev ==> memcpy32_at_contract ret f ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[memcpy_full_contract; memcpy32_at_contract] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `tr:int32->int32->int32->int32->(32 address_uarch_event)list`) THEN
  EXISTS_TAC `tr:int32->int32->int32->int32->(32 address_uarch_event)list` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;
