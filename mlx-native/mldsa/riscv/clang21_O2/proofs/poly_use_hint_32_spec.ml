(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_65_87_spec.ml";;

let rv32_mldsa_use_hint32_mc = define_word_list "rv32_mldsa_use_hint32_mc"
  (term_of_bytes (Bytes.of_string "\x13\x86\x05\x40\xb7\xf6\x3f\x00\x37\x27\x80\xff\x13\x07\xf7\xff\
    \x6f\x00\xc0\x01\x93\x87\xf7\xff\x13\xf8\xf7\x00\x23\x20\x05\x01\
    \x93\x85\x45\x00\x13\x05\x45\x00\x63\x88\xc5\x06\x83\x28\x05\x00\
    \x03\xa3\x05\x00\x93\x87\xf8\x07\x93\xd7\x77\x40\x93\x87\xe7\x7f\
    \x13\x98\xa7\x00\xb3\x07\xf8\x00\x93\x87\x27\x00\x93\xd7\x67\x01\
    \x13\xf8\xf7\x00\x93\x12\x38\x01\x93\x13\x98\x00\xb3\x82\x53\x40\
    \xb3\x88\x12\x01\xb3\x82\x16\x41\x93\xd3\xf2\x41\x93\x93\x13\x00\
    \x93\xd2\xf2\x01\xb3\xe2\x72\x00\xe3\x02\x03\xfa\x33\x88\xe8\x00\
    \x33\x48\x18\x01\x33\x78\x58\x00\x33\x48\x18\x01\xe3\x54\x00\xf9\
    \x93\x87\x17\x00\x6f\xf0\x5f\xf8\x67\x80\x00\x00"));;

let MLDSA65_USE_HINT32_CODE =
  RISCV_SEGMENT_CODE_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32_mldsa_use_hint32_mc (layout_range "mldsa65_poly_use_hint");;

let mldsa_use_hint32_events = new_definition
 `mldsa_use_hint32_events (a:int32) h pc x y last =
   CONS (EventJump(word(pc+40),word(if last then pc+152 else pc+44),last))
   (CONS (EventStore(a,4))
     (APPEND
       (if y:int32 = word 0 then [EventJump(word(pc+120),word(pc+28),T)]
        else APPEND
          (if &0 < ival(mld_decompose_lo_32 x)
           then [EventJump(word(pc+148),word(pc+24),T);
                 EventJump(word(pc+140),word(pc+144),F)]
           else [EventJump(word(pc+140),word(pc+20),T)])
          [EventJump(word(pc+120),word(pc+124),F)])
       [EventLoad(h,4);EventLoad(a,4)]))`;;

let MLDSA_USE_HINT32_ITER_STMT =
 `!pc a h limit x y e.
    aligned 4 a /\ aligned 4 h /\ nonoverlapping (a,4) (word pc,156)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32_mldsa_use_hint32_mc /\
           read PC s = word(pc+44) /\ read A0 s = a /\ read A1 s = h /\
           read A2 s = limit /\ read A3 s = word 4190208 /\
           read A4 s = word 4286586879 /\
           read (memory :> bytes32 a) s = x /\
           read (memory :> bytes32 h) s = y /\ read events s = e)
      (\s. read PC s = word(if word_add h (word 4) = limit
                           then pc+152 else pc+44) /\
           read A0 s = word_add a (word 4) /\ read A1 s = word_add h (word 4) /\
           read (memory :> bytes32 a) s = mld_use_hint_32 x y /\
           read events s = APPEND
             (mldsa_use_hint32_events a h pc x y (word_add h (word 4) = limit)) e)
      (MAYCHANGE [PC;A0;A1;A5;A6;A7;T0;T1;T2] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,4)])`;;

let MLDSA_USE_HINT32_ITER = assume_spec MLDSA_USE_HINT32_ITER_STMT;;
