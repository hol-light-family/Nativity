(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_44_spec.ml";;

let rv32_mldsa44_retry_frame = new_definition
 `rv32_mldsa44_retry_frame =
     MAYCHANGE [PC;A0;S5;S10] ,, MAYCHANGE [events]`;;

let rv32_mldsa44_loop_head = new_definition
 `rv32_mldsa44_loop_head pc n e s <=>
    aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
    read PC s = word(pc+0xa238) /\ read S2 s = word 0x3ffd /\
    read S5 s = word n /\ read events s = e`;;

let rv32_mldsa44_loop_test = new_definition
 `rv32_mldsa44_loop_test pc n reject e s <=>
    aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
    read PC s = word(pc+0xaa1c) /\ read S2 s = word 0x3ffd /\ read S5 s = word n /\
    read S10 s = (if reject then word 0xffffffff else word 0) /\ read events s = e`;;

let rv32_mldsa44_loop_exit = new_definition
 `rv32_mldsa44_loop_exit pc exhausted e s <=>
    aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
    read PC s = word(pc + (if exhausted then 0xaa40 else 0xaa58)) /\
    read S10 s = (if exhausted then word 0xfffffffc else word 0) /\ read events s = e`;;

let rv32_mldsa44_decision_events = new_definition
 `rv32_mldsa44_decision_events pc n reject =
   let j = \i t b. EventJump(word(pc+i):int32,word(pc+t),b) in
   if ~reject then [j 0xaa3c 0xaa58 T;j 0xaa20 0xaa3c T]
   else if n+1 < mld_max_signing_attempts 4 then [j 0xaa30 0xa238 T;j 0xaa20 0xaa24 F]
   else [j 0xaa38 0xaa40 T;j 0xaa30 0xaa34 F;j 0xaa20 0xaa24 F]`;;

(* J can retain the caller's key state, candidate signature, stack
   layout and all other data preserved by the decision instructions. *)
let MLDSA_SIGN44_DECISION_STMT =
 `!pc n reject e J.
    n < mld_max_signing_attempts 4 /\
    (!s s'. J s /\ rv32_mldsa44_retry_frame s s' ==> J s')
    ==> ensures riscv
       (\s. rv32_mldsa44_loop_test pc n reject e s /\ J s)
       (\s. (let tail = APPEND (rv32_mldsa44_decision_events pc n reject) e in
             if reject /\ n+1 < mld_max_signing_attempts 4 then
               rv32_mldsa44_loop_head pc (n+1) tail s
             else rv32_mldsa44_loop_exit pc reject tail s) /\ J s)
       rv32_mldsa44_retry_frame`;;

let MLDSA_SIGN44_DECISION = assume_spec MLDSA_SIGN44_DECISION_STMT;;

(* Compose each iteration through its test, keeping the effects of every
   completed attempt in the caller's frame. *)
let MLDSA_SIGN44_CHAIN_STMT =
 `!last start test finish C.
    C ,, C = C /\
    (!i. i <= last ==> ensures riscv (start i) (test i) C) /\
    (!i. i < last ==> ensures riscv (test i) (start (SUC i)) C) /\
    ensures riscv (test last) finish C
    ==> ensures riscv (start 0) finish C`;;

let MLDSA_SIGN44_CHAIN = assume_spec MLDSA_SIGN44_CHAIN_STMT;;

(* The attempt body runs from mask generation to the status test.  The
   postcondition retains J(SUC i), including any encoded signature. The
   history equation adds the actual branch events to the attempt trace. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP_STMT =
 `!pc last reject body history J C.
    last < mld_max_signing_attempts 4 /\
    (!i. i < last ==> reject i) /\
    (reject last ==> SUC last = mld_max_signing_attempts 4) /\
    C ,, C = C /\ rv32_mldsa44_retry_frame subsumed C /\
    (!i s s'. J (SUC i) s /\ rv32_mldsa44_retry_frame s s' ==> J (SUC i) s') /\
    (!i. history(SUC i) = APPEND (rv32_mldsa44_decision_events pc i (reject i))
                                  (APPEND (body i) (history i))) /\
    (!i. i <= last
         ==> ensures riscv (\s. rv32_mldsa44_loop_head pc i (history i) s /\ J i s)
                          (\s. rv32_mldsa44_loop_test pc i (reject i)
                                 (APPEND (body i) (history i)) s /\ J (SUC i) s) C)
    ==> ensures riscv
         (\s. rv32_mldsa44_loop_head pc 0 (history 0) s /\ J 0 s)
         (\s. rv32_mldsa44_loop_exit pc (reject last) (history(SUC last)) s /\ J (SUC last) s) C`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_BOUNDED_LOOP_STMT;;
