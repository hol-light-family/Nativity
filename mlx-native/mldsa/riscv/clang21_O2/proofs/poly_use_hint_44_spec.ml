(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_44_spec.ml";;

let mldsa44_use_hint_events = new_definition
 `mldsa44_use_hint_events (a:int32) h pc x y i =
    CONS (EventJump(word(pc+0x7ee8),word(if i+1=256 then pc+0x7f70 else pc+0x7eec),(i+1=256)))
    (CONS (EventStore(word_add a (word(4*i)),4))
      (APPEND
        (if y i:int32 = word 0 then [EventJump(word(pc+0x7f44),word(pc+0x7edc),T)]
         else APPEND
           (if &0 < ival(mld_decompose_lo_88 (x i)) then
              [EventJump(word(pc+0x7f58),word(pc+0x7ec8),T)]
            else if mld_decompose_hi_88 (x i) = word 0 then
              [EventJump(word(pc+0x7f64),word(pc+0x7edc),T);
               EventJump(word(pc+0x7f5c),word(pc+0x7f60),F);
               EventJump(word(pc+0x7f58),word(pc+0x7f5c),F)]
            else
              [EventJump(word(pc+0x7f6c),word(pc+0x7edc),T);
               EventJump(word(pc+0x7f5c),word(pc+0x7f68),T);
               EventJump(word(pc+0x7f58),word(pc+0x7f5c),F)])
           [EventJump(word(pc+0x7f44),word(pc+0x7f48),F)])
        [EventLoad(word_add h (word(4*i)),4); EventLoad(word_add a (word(4*i)),4)]))`;;

let MLDSA44_USE_HINT_BOUNDS_STMT =
 `!n a h pc x y. n<=256 ==>
     memaccess_inbounds (ENUMERATEL n (mldsa44_use_hint_events a h pc x y))
       [a,1024;h,1024] [a,1024]`;;

let MLDSA44_USE_HINT_BOUNDS = assume_spec MLDSA44_USE_HINT_BOUNDS_STMT;;

let MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?trace. !e a h x y pc ra mc mf mr.
    aligned 4096 (word pc:int32) /\ aligned 4 a /\ aligned 4 h /\ aligned 4 ra /\
    ALL (nonoverlapping (a,1024)) [h,1024;word pc,libmldsa_size]
    ==> ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
           read PC s = word(pc + mldsa44_poly_use_hint) /\ read RA s = ra /\ C_ARGUMENTS [a;h] s /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = y i) /\
           read events s = e)
      (\s. read PC s = ra /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_poly_use_hint_88 x y i) /\
           read events s = APPEND (trace a h pc ra x y) e /\
           memaccess_inbounds (trace a h pc ra x y) [a,1024;h,1024] [a,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3;T4] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_USE_HINT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
