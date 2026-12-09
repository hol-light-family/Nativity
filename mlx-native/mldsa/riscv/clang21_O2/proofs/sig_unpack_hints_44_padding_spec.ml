(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_count_spec.ml";;

let mldsa44_hint_padding_event = new_definition
 `mldsa44_hint_padding_event (a:int32) pc i =
   [EventJump(word(pc+0x6d74),word(if i+1<80 then pc+0x6d64 else pc+0x6d78),(i+1<80));
    EventJump(word(pc+0x6d68),word(pc+0x6d6c),F);EventLoad(word_add a (word i),1)]`;;

let MLDSA44_HINT_PADDING_BOUNDS_STMT =
 `!n a pc start. start+n<=80 ==>
    memaccess_inbounds (ENUMERATEL n (\j. mldsa44_hint_padding_event a pc (start+j))) [a,80] []`;;

let MLDSA44_HINT_PADDING_BOUNDS = assume_spec MLDSA44_HINT_PADDING_BOUNDS_STMT;;

let MLDSA44_HINT_PADDING_COUNTER_STMT =
 `!i. i<80 ==>
     word_add (word_neg(word(80-i))) (word 1):int32 = word_neg(word(80-(i+1)))`;;

let MLDSA44_HINT_PADDING_COUNTER = assume_spec MLDSA44_HINT_PADDING_COUNTER_STMT;;

let MLDSA44_HINT_PADDING_BRANCH_STMT =
 `!i. i<=80 ==> (~(word_neg(word(80-i)):int32 = word 0) <=> i<80)`;;

let MLDSA44_HINT_PADDING_BRANCH = assume_spec MLDSA44_HINT_PADDING_BRANCH_STMT;;

let MLDSA44_HINT_PADDING_STOP_STMT =
 `!start b:num->byte. start<=80 ==>
     ?stop. start<=stop /\ stop<=80 /\
            (!j. start<=j /\ j<stop ==> b j = word 0) /\
            (stop<80 ==> ~(b stop = word 0))`;;

let MLDSA44_HINT_PADDING_STOP = assume_spec MLDSA44_HINT_PADDING_STOP_STMT;;

(* The scan starts at the first unused slot and ends at the first nonzero
   byte or the byte after the 80 available slots. No stores occur here. *)
let MLDSA_SIG_UNPACK_HINTS_44_PADDING_STMT =
 `!a pc start stop b.
    aligned 4096 (word pc:int32) /\ start<80 /\ start<=stop /\ stop<=80 /\
    (!j. start<=j /\ j<stop ==> b j = word 0) /\
    (stop<80 ==> ~(b stop = word 0))
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6d64) /\
           read A0 s = word_neg(word(80-start)) /\ read A1 s = word_add a (word start) /\
           (!j. j<80 ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\ read events s = e)
      (\s. read PC s = word(if stop=80 then pc+0x6d78 else pc+0x6dbc) /\
           (stop=80 ==> read A0 s = word 0) /\
           read events s = APPEND delta e /\ memaccess_inbounds delta [a,80] [])
      (MAYCHANGE [PC;A0;A1;A2] ,, MAYCHANGE [events])`;;

let MLDSA_SIG_UNPACK_HINTS_44_PADDING = assume_spec MLDSA_SIG_UNPACK_HINTS_44_PADDING_STMT;;

let MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT_STMT =
 `!sig pc row n b.
    aligned 4096 (word pc:int32) /\ row<4 /\ n<=80
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6d40) /\ read S0 s = sig /\ read S1 s = word row /\ read S3 s = word n /\
           (!j. j<80 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word j))) s = b j) /\
           read events s = e)
      (\s. read PC s = word(pc+0x6dc0) /\
           C_RETURN s = (if row=3 /\ ~(!j. n<=j /\ j<80 ==> b j = word 0)
                         then word 4294967295 else word 0) /\
           read events s = APPEND delta e /\ memaccess_inbounds delta [word_add sig (word 2336),80] [])
      (MAYCHANGE [PC;A0;A1;A2;S0] ,, MAYCHANGE [events])`;;

let MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT = assume_spec MLDSA_SIG_UNPACK_HINTS_44_PADDING_RESULT_STMT;;
