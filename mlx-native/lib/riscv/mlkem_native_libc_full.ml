(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Combined contracts for memset and memcpy, for correctness and for         *)
(* constant time and memory safety together, and their relation to the       *)
(* separate contracts in lib/riscv/mlkem_native_libc.ml, as                  *)
(* lib/arm/mlkem_native_libc_full.ml and mldsa/arm/lib/mldsa_native_libc.ml  *)
(* state them for AArch64.                                                   *)
(*                                                                           *)
(* Callers whose events depend on the result of a call need the result and   *)
(* the events of the call at the same time. A correctness contract and a     *)
(* safety contract are separate ensures statements, whose postconditions     *)
(* might hold at different points of an execution, so they cannot be         *)
(* combined after the fact: the combined contract states both in one ensures *)
(* statement, and it implies the two separate contracts, so that it can      *)
(* replace them as the hypothesis of the theorems for the callers.           *)
(* memset_full_contract is needed for memset, which zeroes the contexts of   *)
(* the SHAKE128 functions used in the rejection sampling of the matrix, and  *)
(* memcpy_full_contract for memcpy, which the RV32IM binary of mlkem-native  *)
(* calls to copy the seed of the matrix before it samples some of its        *)
(* entries.                                                                  *)
(* ========================================================================= *)

needs "lib/riscv/mlkem_native_libc.ml";;

let memset_full_contract = new_definition
 `memset_full_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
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
                  (!i. i < val len
                       ==> read (memory :> bytes8(word_add dst (word i))) s =
                           word_zx c) /\
                  (?e2. read events s = APPEND e2 e /\
                        e2 = f_events dst c len returnaddress /\
                        memaccess_inbounds e2
                          [dst,val len; ea,el] [dst,val len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(dst,val len)])`;;

let memcpy_full_contract = new_definition
 `memcpy_full_contract (f:int32) (ea:int32) (el:num) (ev:num) <=>
    ?f_events.
      !e dst src len x returnaddress.
        aligned 4 returnaddress /\ nonoverlapping (dst,val len) (ea,el) /\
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

(* ------------------------------------------------------------------------- *)
(* The combined contracts imply the separate ones: for the correctness       *)
(* contracts the events in the precondition can be any, and for the safety   *)
(* contract of memcpy the source bytes are those of the initial state.       *)
(* ------------------------------------------------------------------------- *)

let MEMSET_FULL_CONTRACT = prove
 (`!f ea el ev.
        memset_full_contract f ea el ev
        ==> memset_contract f ea el ev /\ memset_safety_contract f ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[memset_full_contract; memset_contract;
              memset_safety_contract] THEN
  DISCH_TAC THEN CONJ_TAC THEN
  FIRST_ASSUM(fun th ->
    (RISCV_CORRECT_OF_FULL_TAC th ORELSE RISCV_SAFE_OF_FULL_TAC th)));;

let MEMCPY_FULL_CONTRACT = prove
 (`!f ea el ev.
        memcpy_full_contract f ea el ev
        ==> memcpy_contract f ea el ev /\ memcpy_safety_contract f ea el ev`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[memcpy_full_contract; memcpy_contract;
              memcpy_safety_contract] THEN
  DISCH_TAC THEN CONJ_TAC THEN
  FIRST_ASSUM(fun th ->
    (RISCV_CORRECT_OF_FULL_TAC th ORELSE RISCV_SAFE_OF_FULL_TAC th)));;
