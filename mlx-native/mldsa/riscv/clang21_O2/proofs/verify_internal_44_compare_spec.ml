(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "lib/riscv/steps.ml";;

needs "riscv/proofs/consttime.ml";;

(* The loop has two accumulators. Only the low byte of the OR contributes
   to the result. The two uses of the XOR accumulator in the mask cancel. *)
let mldsa_verify_diff = define
 `(mldsa_verify_diff x y 0 = word 0:byte) /\
   (mldsa_verify_diff x y (SUC i) =
    word_or (word_xor (y i) (x i)) (mldsa_verify_diff x y i))`;;

let MLDSA_VERIFY_DIFF_ZERO_STMT =
 `!n x y. mldsa_verify_diff x y n = word 0 <=> !i. i<n ==> x i = y i`;;

let MLDSA_VERIFY_DIFF_ZERO = assume_spec MLDSA_VERIFY_DIFF_ZERO_STMT;;

let mldsa_verify44_cmp_events = new_definition
 `mldsa_verify44_cmp_events p q pc i =
   [EventJump(word(pc+0xb52c),word(if i+1<32 then pc+0xb510 else pc+0xb530),(i+1<32));
    EventLoad(word_add q (word i):int32,1); EventLoad(word_add p (word i):int32,1)]`;;

let MLDSA_VERIFY44_CMP_INBOUNDS_STMT =
 `!n p q pc. n <= 32 ==>
   memaccess_inbounds (ENUMERATEL n (mldsa_verify44_cmp_events p q pc)) [p,32;q,32] []`;;

let MLDSA_VERIFY44_CMP_INBOUNDS = assume_spec MLDSA_VERIFY44_CMP_INBOUNDS_STMT;;

let MLDSA_VERIFY44_CMP_BRANCH_STMT =
 `!i (q:int32). i<32 ==>
    (~(word_add (word_add q (word i)) (word 1) = word_add q (word 32)) <=> i+1<32)`;;

let MLDSA_VERIFY44_CMP_BRANCH = assume_spec MLDSA_VERIFY44_CMP_BRANCH_STMT;;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE_STMT =
 `!e pc sp p q x y.
    word_add sp (word 0x5c40) = p /\ word_add sp (word 0x5c20) = q
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xb4f0) /\ read SP s = sp /\ read S1 s = q /\
          (!i. i<32 ==> read(memory :> bytes8(word_add p (word i))) s = x i) /\
          (!i. i<32 ==> read(memory :> bytes8(word_add q (word i))) s = y i) /\
          read events s = e)
     (\s. read PC s = word(pc+0xb55c) /\
          read S3 s = (if !i. i<32 ==> x i = y i then word 0 else word 0xfffffffa) /\
          read events s = APPEND (ENUMERATEL 32 (mldsa_verify44_cmp_events p q pc)) e /\
          memaccess_inbounds (ENUMERATEL 32 (mldsa_verify44_cmp_events p q pc)) [p,32;q,32] [])
     (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;S1;S3] ,, MAYCHANGE [events])`;;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE = assume_spec MLDSA_VERIFY_INTERNAL_44_CHALLENGE_COMPARE_STMT;;
