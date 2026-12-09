(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_iteration_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_stream_spec.ml";;

let mldsa_rv32_challenge44_invariant = new_definition
 `mldsa_rv32_challenge44_invariant sp poly challenge tested (s:riscvstate) <=>
    let block = (7+tested) DIV 136 in
    let cursor = (7+tested) MOD 136+1 in
    let data = mld_poly_challenge_step 39 (mld_shake256_byte 32 challenge) tested in
    let sponge = mldsa_rv32_challenge44_state challenge block in
    read SP s = sp /\ read S1 s = poly /\ read S2 s = word_add sp (word 224) /\
    read S3 s = word 136 /\ read S7 s = word 1 /\ read S8 s = word 256 /\
    read A0 s = word cursor /\ read S6 s = word(217+FST data) /\
    (word_join (read S4 s) (read S5 s):int64) =
      word_ushr (mld_poly_challenge_signs(mld_shake256_byte 32 challenge)) (FST data) /\
    read(memory :> wbytes(word_add sp (word 16))) s = sponge /\
    read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
    read(memory :> bytes(word_add sp (word 224),136)) s = val sponge MOD 2 EXP 1088 /\
    (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = SND data i)`;;

let MLDSA44_CHALLENGE_STREAM_ITERATION_STMT =
 `!pc sp poly challenge tested.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size] /\
    mld_poly_challenge_terminates 39 32 challenge /\
    tested < mld_poly_challenge_bytes 39 (mld_shake256_byte 32 challenge)
    ==> ?delta. !e mc mf rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+0x8a68) /\
          mldsa_rv32_challenge44_invariant sp poly challenge tested s /\ read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(if tested+1 < mld_poly_challenge_bytes 39 (mld_shake256_byte 32 challenge)
                           then pc+0x8a68 else pc+0x8ac8) /\
          mldsa_rv32_challenge44_invariant sp poly challenge (tested+1) s /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`;;

let MLDSA44_CHALLENGE_STREAM_ITERATION = assume_spec MLDSA44_CHALLENGE_STREAM_ITERATION_STMT;;

let MLDSA44_CHALLENGE_LOOP_STMT =
 `!pc sp poly challenge.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size] /\
    mld_poly_challenge_terminates 39 32 challenge
    ==> ?delta. !e mc mf rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+0x8a68) /\
          mldsa_rv32_challenge44_invariant sp poly challenge 0 s /\ read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+0x8ac8) /\ read SP s = sp /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s =
                         mld_poly_challenge 39 32 challenge i) /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`;;

let MLDSA44_CHALLENGE_LOOP = assume_spec MLDSA44_CHALLENGE_LOOP_STMT;;
