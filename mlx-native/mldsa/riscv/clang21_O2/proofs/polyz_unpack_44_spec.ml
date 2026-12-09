(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/polyz_unpack_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_packing.ml";;

let mldsa_polyz44_events = new_definition
 `mldsa_polyz44_events (d:int32) a pc i =
   let ld = \j. EventLoad(word_add a (word(9*i+j)),1) in
   let st = \j. EventStore(word_add d (word(16*i+4*j)),4) in
   [EventJump(word(pc+236),word(if i+1<64 then pc+16 else pc+240),(i+1<64));
    st 3; st 2; st 1; st 0; ld 8; st 3; ld 7; st 3; ld 6; st 2; ld 6; st 2; ld 5; st 2; ld 4; st 1; ld 4; st 1; ld 3; st 1; ld 2; st 0; ld 2; st 0; ld 1; st 0; ld 0]`;;

let MLDSA_POLYZ44_BOUNDS_STMT =
 `!n d a pc. n<=64 ==> memaccess_inbounds (ENUMERATEL n (mldsa_polyz44_events d a pc))
                       [a,576; d,1024] [d,1024]`;;

let MLDSA_POLYZ44_BOUNDS = assume_spec MLDSA_POLYZ44_BOUNDS_STMT;;

let MLDSA_POLYZ44_BRANCH_STMT =
 `!a:int32 i. i<64 ==>
    (~(word_add (word_add a (word(9*i+4))) (word 9) = word_add a (word 580)) <=> i+1<64)`;;

let MLDSA_POLYZ44_BRANCH = assume_spec MLDSA_POLYZ44_BRANCH_STMT;;

let MLDSA_POLYZ44_PREFIX_STMT =
 `!P i. (!j. j<4*(i+1) ==> P j) <=>
    (!j. j<4*i ==> P j) /\ P(4*i) /\ P(4*i+1) /\ P(4*i+2) /\ P(4*i+3)`;;

let MLDSA_POLYZ44_PREFIX = assume_spec MLDSA_POLYZ44_PREFIX_STMT;;

(* LLVM rereads the shared bytes and writes intermediate words. The
   functional claim uses the four final stores in each 9-byte group. *)
let MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL_STMT =
 `?trace. !e d a x pc ra.
     aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,576) /\
     nonoverlapping (d,1024) (word pc,244)
     ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32im_mldsa_multilevel_O2_mldsa44_polyz_unpack_mc /\
           read PC s = word pc /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
           (!j. j<576 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyz_unpack_17 x j) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace d a pc ra /\
                 memaccess_inbounds e2 [a,576;d,1024] [d,1024]))
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(d,1024)])`;;

let MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL = assume_spec MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL_STMT;;
