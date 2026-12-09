(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_loop_spec.ml";;

let MLDSA44_HINT_ORDER_STOP_STMT =
 `!lo stop (b:num->byte). lo<stop ==>
    ?last. lo<last /\ last<=stop /\
           (!j. lo<j /\ j<last ==> val(b(j-1))<val(b j)) /\
           (last<stop ==> ~(val(b(last-1))<val(b last)))`;;

let MLDSA44_HINT_ORDER_STOP = assume_spec MLDSA44_HINT_ORDER_STOP_STMT;;

(* The first index is special. The function stores it without comparing it
   with the last index of the preceding row. *)
let MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX_STMT =
 `!sig h pc lo stop b.
    lo<=stop /\ stop<=80 /\ aligned 4 h /\
    ALL (nonoverlapping (h,1024)) [word pc,libmldsa_size;word_add sig (word 2336),80]
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6d1c) /\
           read S0 s = sig /\ read S2 s = h /\ read S3 s = word stop /\ read S4 s = word lo /\
           read S5 s = word_add sig (word 2047) /\
           (!j. j<80 ==> read(memory :> bytes8(word_add sig (word(2336+j)))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = e)
      (\s. read PC s = word(pc+(if lo+1<stop then 0x6dac else 0x6d40)) /\
           (lo+1<stop ==> read A0 s = word 1 /\ read A1 s = word(lo+1) /\
            read A2 s = word_add sig (word(2336+lo)) /\ read A3 s = word_add sig (word(2336+(lo+1)))) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
                       (if lo<stop /\ i=val(b lo) then word 1 else word 0)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sig (word 2336),80] [h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;S5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])`;;

let MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX = assume_spec MLDSA_SIG_UNPACK_HINTS_44_FIRST_INDEX_STMT;;

let MLDSA44_HINT_INDEX_SPLIT_STMT =
 `!lo stop b (x:num->int32) i. lo<stop ==>
    (if ?k. lo+1<=k /\ k<stop /\ val((b:num->byte) k)=i then word 1 else
         if i=val(b lo) then word 1 else x i) =
    (if ?k. lo<=k /\ k<stop /\ val(b k)=i then word 1 else x i)`;;

let MLDSA44_HINT_INDEX_SPLIT = assume_spec MLDSA44_HINT_INDEX_SPLIT_STMT;;

let MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT_STMT =
 `!sig h pc lo stop (b:num->byte).
    lo<=stop /\ stop<=80 /\ aligned 4 h /\
    ALL (nonoverlapping (h,1024)) [word pc,libmldsa_size;word_add sig (word 2336),80]
    ==> ?delta. !e.
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6d1c) /\ read S0 s = sig /\ read S2 s = h /\
           read S3 s = word stop /\ read S4 s = word lo /\ read S5 s = word_add sig (word 2047) /\
           (!j. j<80 ==> read(memory :> bytes8(word_add sig (word(2336+j)))) s = b j) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = word 0) /\
           read events s = e)
      (\s. let ok = !j. lo<j /\ j<stop ==> val(b(j-1))<val(b j) in
           read PC s = word(pc+(if ok then 0x6d40 else 0x6dbc)) /\
           (ok ==> !i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
             (if ?j. lo<=j /\ j<stop /\ val(b j)=i then word 1 else word 0)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [word_add sig (word 2336),80] [h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;S5] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(h,1024)])`;;

let MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT = assume_spec MLDSA_SIG_UNPACK_HINTS_44_INDEX_RESULT_STMT;;
