(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_refill_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

let mldsa_rv32_challenge44_frame = new_definition
 `mldsa_rv32_challenge44_frame sp poly =
   MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6] ,,
   MAYCHANGE [memory :> bytes(word_sub sp (word 320),320);
              memory :> bytes(word_add sp (word 16),204);
              memory :> bytes(word_add sp (word 224),136);
              memory :> bytes(poly,1024)]`;;

let mldsa_rv32_challenge44_bounds = new_definition
 `mldsa_rv32_challenge44_bounds pc (sp:int32) poly delta <=>
   memaccess_inbounds delta
       [word_sub sp (word 320),320;word_add sp (word 16),204;
        word_add sp (word 224),136;word(pc + rodata_mld_KeccakF_RoundConstants),192;poly,1024]
       [word_sub sp (word 320),320;word_add sp (word 16),204;
        word_add sp (word 224),136;poly,1024]`;;

let MLDSA44_CHALLENGE_ITERATION_STMT =
 `!pc sp poly pos limit (candidate:byte).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    pos<=136 /\ limit<256 /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size]
    ==> ?delta. !e oldstate buffer lo hi coeffs mc mf rb.
    let refill = pos=136 in
    let cursor = if refill then 0 else pos in
    let newstate = if refill then keccak_f1600 oldstate else oldstate in
    let newbuffer = if refill then val newstate MOD 2 EXP 1088 else buffer in
    let index = val candidate in
    let keep = index<=limit in
    candidate = word((newbuffer DIV 2 EXP (8*cursor)) MOD 256)
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+0x8a68) /\ read SP s = sp /\ read S1 s = poly /\
          read A0 s = word pos /\ read S6 s = word limit /\ read S5 s = lo /\ read S4 s = hi /\
          read S2 s = word_add sp (word 224) /\ read S3 s = word 136 /\
          read S7 s = word 1 /\ read S8 s = word 256 /\
          read(memory :> wbytes(word_add sp (word 16))) s = oldstate /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = buffer /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = coeffs i) /\
          read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+(if keep /\ limit+1=256 then 0x8ac8 else 0x8a68)) /\
          read SP s = sp /\ read S1 s = poly /\ read S2 s = word_add sp (word 224) /\
          read S3 s = word 136 /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read A0 s = word(cursor+1) /\ read S6 s = word(if keep then limit+1 else limit) /\
          word_join (read S4 s) (read S5 s) =
            (if keep then word_ushr (word_join hi lo) 1 else word_join hi lo):int64 /\
          read(memory :> wbytes(word_add sp (word 16))) s = newstate /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = newbuffer /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s =
             if keep /\ i=index then (if bit 0 lo then word_neg(word 1) else word 1)
             else if keep /\ i=limit then coeffs index else coeffs i) /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`;;

let MLDSA44_CHALLENGE_ITERATION = assume_spec MLDSA44_CHALLENGE_ITERATION_STMT;;
