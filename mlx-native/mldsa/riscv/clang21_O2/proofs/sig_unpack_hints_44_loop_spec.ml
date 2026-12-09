(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_order_spec.ml";;

let mldsa44_hint_index_events = new_definition
 `mldsa44_hint_index_events (a:int32) h pc stop (b:num->byte) j =
    [EventJump(word(pc+0x6da8),word(pc+(if j+1=stop then 0x6d40 else 0x6dac)),(j+1=stop));
     EventStore(word_add h (word(4*val(b j))),4);
     EventJump(word(pc+0x6db8),word(pc+0x6d90),T);
     EventLoad(word_add a (word(j-1)),1);
     EventJump(word(pc+0x6db0),word(pc+0x6db4),F);
     EventLoad(word_add a (word j),1)]`;;

let MLDSA44_HINT_INDEX_BOUNDS_STMT =
 `!n a h pc stop b first. 0<first /\ first+n<=80 ==>
    memaccess_inbounds
      (ENUMERATEL n (\j. mldsa44_hint_index_events a h pc stop b (first+j))) [a,80] [h,1024]`;;

let MLDSA44_HINT_INDEX_BOUNDS = assume_spec MLDSA44_HINT_INDEX_BOUNDS_STMT;;

let MLDSA44_HINT_INDEX_PREFIX_STMT =
 `!first j b x i. first<=j ==>
     (if i=val((b:num->byte) j) then word 1 else
        if ?k. first<=k /\ k<j /\ val(b k)=i then word 1 else x i):int32 =
      (if ?k. first<=k /\ k<j+1 /\ val(b k)=i then word 1 else x i)`;;

let MLDSA44_HINT_INDEX_PREFIX = assume_spec MLDSA44_HINT_INDEX_PREFIX_STMT;;

(* Process a nonempty prefix of the remaining indices. A shorter prefix
   leaves the machine at the comparison of the first unprocessed index. *)
let MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP_STMT =
 `!a h pc lo first last stop (b:num->byte) (x:num->int32) e.
    lo<first /\ first<last /\ last<=stop /\ stop<=80 /\ aligned 4 h /\
    nonoverlapping (h,1024) (word pc,libmldsa_size) /\ nonoverlapping (h,1024) (a,80) /\
    (!j. first<=j /\ j<last ==> val(b(j-1))<val(b j))
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6dac) /\
           read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read A0 s = word 1 /\ read A1 s = word first /\
           read A2 s = word_add a (word(first-1)) /\ read A3 s = word_add a (word first) /\
           (!j. j<80 ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+(if last=stop then 0x6d40 else 0x6dac)) /\
           read A0 s = word 1 /\ read A1 s = word last /\
           read A2 s = word_add a (word(last-1)) /\ read A3 s = word_add a (word last) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?k. first<=k /\ k<last /\ val(b k)=i then word 1 else x i)) /\
           read events s = APPEND
             (ENUMERATEL (last-first) (\j. mldsa44_hint_index_events a h pc stop b (first+j))) e)
      (MAYCHANGE [PC;A1;A2;A3;A4;A5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])`;;

let MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP = assume_spec MLDSA_SIG_UNPACK_HINTS_44_ORDER_LOOP_STMT;;
