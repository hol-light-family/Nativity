(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_32_spec.ml";;

let mldsa_use_hint32_rounds = new_definition
 `mldsa_use_hint32_rounds a h pc x y i =
    mldsa_use_hint32_events (word_add a (word(4*i)))
      (word_add h (word(4*i))) pc (x i) (y i) (i+1=256)`;;

let MLDSA_USE_HINT32_BOUNDS_STMT =
 `!n a h pc x y. n<=256 ==>
     memaccess_inbounds (ENUMERATEL n ((mldsa_use_hint32_rounds a h pc x y)))
       [a,1024;h,1024] [a,1024]`;;

let MLDSA_USE_HINT32_BOUNDS = assume_spec MLDSA_USE_HINT32_BOUNDS_STMT;;

let MLDSA_USE_HINT32_FULL_STMT =
 `?trace. !e a h x y pc ra.
    aligned 4 a /\ aligned 4 h /\ aligned 4 ra /\
    nonoverlapping (a,1024) (h,1024) /\
    nonoverlapping (a,1024) (word pc,156)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32_mldsa_use_hint32_mc /\
           read PC s = word pc /\ read RA s = ra /\ C_ARGUMENTS [a;h] s /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = y i) /\
           read events s = e)
      (\s. read PC s = ra /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s =
                          mld_poly_use_hint_32 x y i) /\
           read events s = APPEND (trace a h pc ra x y) e /\
           memaccess_inbounds (trace a h pc ra x y) [a,1024;h,1024] [a,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_USE_HINT32_FULL = assume_spec MLDSA_USE_HINT32_FULL_STMT;;
