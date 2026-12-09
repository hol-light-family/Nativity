(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_challenge.ml";;

(* mldsa_native_challenge.ml loads common/consttime.ml, which leaves the    *)
(* type of GEN_PROVE_SAFETY_SPEC_TAC open; riscv/proofs/consttime.ml uses  *)
(* it and so fixes the type, as the native build of a proof requires.      *)

needs "riscv/proofs/consttime.ml";;

let MLDSA44_CHALLENGE_EXEC =
  MLDSA_SIGNING_EXEC "mldsa44_poly_challenge" (layout_range "mldsa44_poly_challenge");;

let MLDSA44_CHALLENGE_PROBE_STMT =
 `!pc e buf pos limit candidate.
    pos<136 /\ limit<256
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0x8a58) /\ read A0 s = word pos /\
          read S2 s = buf /\ read S6 s = word limit /\
          read(memory :> bytes8(word_add buf (word pos))) s = candidate /\
          read events s = e)
     (\s. read PC s = word(pc+(if val candidate<=limit then 0x8a88 else 0x8a68)) /\
          read A0 s = word(pos+1) /\ read A1 s = word_zx candidate /\
          read events s = APPEND
          [EventJump(word(pc+0x8a64),word(pc+(if val candidate<=limit then 0x8a88 else 0x8a68)),
                     (val candidate<=limit)); EventLoad(word_add buf (word pos),1)] e)
     (MAYCHANGE [PC;A0;A1] ,, MAYCHANGE [events])`;;

let MLDSA44_CHALLENGE_PROBE = assume_spec MLDSA44_CHALLENGE_PROBE_STMT;;

let MLDSA44_CHALLENGE_BUFFER_AVAILABLE_STMT =
 `!pc e pos. pos<136
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0x8a68) /\ read A0 s = word pos /\
          read S3 s = word 136 /\ read events s = e)
     (\s. read PC s = word(pc+0x8a58) /\
          read events s = APPEND [EventJump(word(pc+0x8a68),word(pc+0x8a58),T)] e)
     (MAYCHANGE [PC] ,, MAYCHANGE [events])`;;

let MLDSA44_CHALLENGE_BUFFER_AVAILABLE = assume_spec MLDSA44_CHALLENGE_BUFFER_AVAILABLE_STMT;;

let MLDSA44_CHALLENGE_MODEL_STEP_STMT =
 `!(stream:num->byte) tested.
    let (count,poly) = mld_poly_challenge_step 39 stream tested in
    let limit = 217 + count in
    let candidate = val(stream(8+tested)) in
    let signs = word_ushr (mld_poly_challenge_signs stream) count in
    count<39
    ==> (mld_poly_challenge_step 39 stream (tested+1) =
         if candidate<=limit then
           (count+1,(\i. if i=candidate then
                          (if bit 0 signs then word_neg(word 1) else word 1)
                        else if i=limit then poly candidate else poly i))
         else (count,poly))`;;

let MLDSA44_CHALLENGE_MODEL_STEP = assume_spec MLDSA44_CHALLENGE_MODEL_STEP_STMT;;

let MLDSA44_CHALLENGE_SIGN_WORDS_STMT =
 `!(lo:int32) (hi:int32).
      word_sub (word 1) (word_and (word_shl lo 1) (word 2)) =
      (if bit 0 lo then word_neg(word 1) else word 1) /\
      (word_join (word_ushr hi 1)
         (word_or (word_ushr lo 1) (word_shl hi 31)):int64) =
      word_ushr (word_join hi lo) 1`;;

let MLDSA44_CHALLENGE_SIGN_WORDS = assume_spec MLDSA44_CHALLENGE_SIGN_WORDS_STMT;;

let MLDSA44_CHALLENGE_ACCEPT_STMT =
 `!pc e poly candidate limit lo hi old untouched.
    aligned 4 poly /\ candidate<=limit /\ limit<256 /\
    nonoverlapping (poly,1024) (word(pc + load1),load1_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0x8a88) /\ read A1 s = word candidate /\
          read S1 s = poly /\ read S5 s = lo /\ read S4 s = hi /\
          read S6 s = word limit /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read(memory :> bytes32(word_add poly (word(4*candidate)))) s = old /\
          (!i. i<256 /\ ~(i=candidate) /\ ~(i=limit) ==>
               read(memory :> bytes32(word_add poly (word(4*i)))) s = untouched i) /\
          read events s = e)
     (\s. read PC s = word(pc+(if limit+1=256 then 0x8ac8 else 0x8a68)) /\
          read S6 s = word(limit+1) /\
          word_join (read S4 s) (read S5 s) =
             (word_ushr (word_join hi lo) 1:int64) /\
          read(memory :> bytes32(word_add poly (word(4*candidate)))) s =
             (if bit 0 lo then word_neg(word 1) else word 1) /\
          (~(candidate=limit) ==>
           read(memory :> bytes32(word_add poly (word(4*limit)))) s = old) /\
          (!i. i<256 /\ ~(i=candidate) /\ ~(i=limit) ==>
               read(memory :> bytes32(word_add poly (word(4*i)))) s = untouched i) /\
          read events s = APPEND
           [EventJump(word(pc+0x8ac4),word(pc+(if limit+1=256 then 0x8ac8 else 0x8a68)),
                      ~(limit+1=256));
            EventStore(word_add poly (word(4*candidate)),4);
            EventStore(word_add poly (word(4*limit)),4);
            EventLoad(word_add poly (word(4*candidate)),4)] e)
     (MAYCHANGE [PC;A1;A2;A3;A4;S4;S5;S6] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes32(word_add poly (word(4*candidate)));
                 memory :> bytes32(word_add poly (word(4*limit)))])`;;

let MLDSA44_CHALLENGE_ACCEPT = assume_spec MLDSA44_CHALLENGE_ACCEPT_STMT;;
