(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_packing.ml";;

needs "lib/riscv/image.ml";;

let rv32_mldsa_polyz20_mc = define_word_list "rv32_mldsa_polyz20_mc"
  (term_of_bytes (Bytes.of_string "\x13\x86\x25\x00\x93\x85\x25\x28\xb7\x06\x08\x00\x03\x47\xe6\xff\
    \x23\x20\xe5\x00\x83\x47\xf6\xff\x93\x97\x87\x00\x33\xe7\xe7\x00\
    \x23\x20\xe5\x00\x83\x47\x06\x00\x93\x97\xc7\x01\x93\xd7\xc7\x00\
    \x33\xe7\xe7\x00\x23\x20\xe5\x00\x83\x47\x06\x00\x93\xd7\x47\x00\
    \x23\x22\xf5\x00\x03\x48\x16\x00\x13\x18\x48\x00\xb3\x67\xf8\x00\
    \x23\x22\xf5\x00\x03\x48\x26\x00\x33\x87\xe6\x40\x13\x06\x56\x00\
    \x13\x18\xc8\x00\xb3\x67\xf8\x00\xb3\x87\xf6\x40\x23\x20\xe5\x00\
    \x23\x22\xf5\x00\x13\x05\x85\x00\xe3\x1a\xb6\xf8\x67\x80\x00\x00"));;

let mldsa_polyz20_events = new_definition
 `mldsa_polyz20_events (d:int32) a pc i =
   let ld = \j. EventLoad(word_add a (word(5*i+j)),1) in
   let st = \j. EventStore(word_add d (word(8*i+4*j)),4) in
   [EventJump(word(pc+120),word(if i+1<128 then pc+12 else pc+124),(i+1<128));
    st 1; st 0; ld 4; st 1; ld 3; st 1; ld 2; st 0; ld 2; st 0; ld 1; st 0; ld 0]`;;

let MLDSA_POLYZ20_BOUNDS_STMT =
 `!n d a pc. n<=128 ==> memaccess_inbounds (ENUMERATEL n (mldsa_polyz20_events d a pc))
                       [a,640; d,1024] [d,1024]`;;

let MLDSA_POLYZ20_BOUNDS = assume_spec MLDSA_POLYZ20_BOUNDS_STMT;;

let MLDSA_POLYZ20_BRANCH_STMT =
 `!a:int32 i. i<128 ==>
    (~(word_add (word_add a (word(5*i+2))) (word 5) = word_add a (word 642)) <=> i+1<128)`;;

let MLDSA_POLYZ20_BRANCH = assume_spec MLDSA_POLYZ20_BRANCH_STMT;;

let MLDSA_POLYZ20_PREFIX_STMT =
 `!P i. (!j. j<2*(i+1) ==> P j) <=>
    (!j. j<2*i ==> P j) /\ P(2*i) /\ P(2*i+1)`;;

let MLDSA_POLYZ20_PREFIX = assume_spec MLDSA_POLYZ20_PREFIX_STMT;;

(* LLVM rereads the shared bytes and writes intermediate words. The
   functional claim uses the two final stores in each five-byte group. *)
let MLDSA_POLYZ20_SUBROUTINE_FULL_STMT =
 `?trace. !e d a x pc ra.
     aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,640) /\
     nonoverlapping (d,1024) (word pc,128)
     ==> ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32_mldsa_polyz20_mc /\
           read PC s = word pc /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
           (!j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyz_unpack_19 x j) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace d a pc ra /\
                 memaccess_inbounds e2 [a,640;d,1024] [d,1024]))
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(d,1024)])`;;

let MLDSA_POLYZ20_SUBROUTINE_FULL = assume_spec MLDSA_POLYZ20_SUBROUTINE_FULL_STMT;;

(* Check the decoder's 128-byte body against a target executable segment,
   then expose the relocated image-load premise used by the image lift. *)
let rv32_mldsa_polyz_unpack_image_code image_def load1 segment_va entry mc =
  let segment = RISCV_SEGMENT_CODE_RULE load1 segment_va mc
                  (entry,entry + 128) in
  let loaded = RISCV_EXECUTABLE_LOADED_RULE image_def load1 segment_va in
  GENL (fst(strip_forall(concl loaded)))
    (IMP_TRANS (SPEC_ALL loaded) (SPEC_ALL segment));;
