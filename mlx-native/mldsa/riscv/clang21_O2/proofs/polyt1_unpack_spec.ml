(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_44_spec.ml";;

let mldsa_polyt1_unpack_events = new_definition
 `mldsa_polyt1_unpack_events (d:int32) a pc i =
    let ld = \j. EventLoad(word_add a (word(5*i+j)),1) in
    let st = \j. EventStore(word_add d (word(16*i+4*j)),4) in
    [EventJump(word(pc+0x798c),word(if i+1<64 then pc+0x791c else pc+0x7990),(i+1<64));
     st 3;ld 4;ld 3;st 2;ld 3;ld 2;st 1;ld 2;ld 1;st 0;ld 0;ld 1]`;;

let MLDSA_POLYT1_UNPACK_BOUNDS_STMT =
 `!n d a pc. n<=64 ==> memaccess_inbounds (ENUMERATEL n (mldsa_polyt1_unpack_events d a pc))
                                     [a,320;d,1024] [d,1024]`;;

let MLDSA_POLYT1_UNPACK_BOUNDS = assume_spec MLDSA_POLYT1_UNPACK_BOUNDS_STMT;;

let MLDSA_POLYT1_UNPACK_BRANCH_STMT =
 `!d:int32 i. i<64 ==>
    (~(word_add (word_add d (word(16*i+8))) (word 16) = word_add d (word 1032)) <=> i+1<64)`;;

let MLDSA_POLYT1_UNPACK_BRANCH = assume_spec MLDSA_POLYT1_UNPACK_BRANCH_STMT;;

let MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?trace. !e d a x pc ra cp ms rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
     aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,320) /\
     nonoverlapping (d,1024) (word pc,libmldsa_size)
     ==> ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc + mldsa_polyt1_unpack) /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
            (!j. j<320 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
       (\s. read PC s = ra /\
            (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyt1_unpack x j) /\
            read events s = APPEND (trace d a pc ra) e /\ memaccess_inbounds (trace d a pc ra) [a,320;d,1024] [d,1024])
       (MAYCHANGE [PC;A0;A1;A2;A3;A4] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(d,1024)])`;;

let MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYT1_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
