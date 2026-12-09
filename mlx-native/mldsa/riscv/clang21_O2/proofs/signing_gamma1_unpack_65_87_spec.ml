(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_decode_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_shake_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

let MLDSA_SIGNING_GAMMA1_READ_640_STMT =
 `!s:riscvstate a M. read(memory :> bytes(a,680)) s =
      mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5 ==>
      !j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s = mld_shake256_stream 66 M j`;;

let MLDSA_SIGNING_GAMMA1_READ_640 = assume_spec MLDSA_SIGNING_GAMMA1_READ_640_STMT;;

let mldsa_signing_gamma1_unpack_wide name entry finish decoders =
  let at=vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral finish,`finish:num`] in
  prove (at `!pc sp d. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    (!j. j<4 ==> aligned 4 (d j)) /\ PAIRWISE nonoverlapping [d 0,1024;d 1,1024;d 2,1024;d 3,1024] /\
    ALLPAIRS nonoverlapping [d 0,1024;d 1,1024;d 2,1024;d 3,1024] [sp,4096;word pc,libmldsa_size] ==>
    ?delta. !e cp ms rb seed (nonce:num->int16).
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\
            read S4 s = d 0 /\ read S3 s = d 1 /\ read S2 s = d 2 /\ read(memory :> bytes32(word_add sp (word 28))) s = d 3 /\
            (!j. j<4 ==> read(memory :> bytes(word_add sp (word(1216+704*j)),680)) s =
                mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 (seed+2 EXP 512*val(nonce j))) 5) /\
            read events s = e)
       (\s. read PC s = word(pc+finish) /\
            (!j. j<4 ==> !i. i<256 ==> read(memory :> bytes32(word_add (d j) (word(4*i)))) s =
                              mld_poly_uniform_gamma1_19 seed (nonce j) i) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_add sp (word 28),4;word_add sp (word 1216),2816;d 0,1024;d 1,1024;d 2,1024;d 3,1024]
                                     [d 0,1024;d 1,1024;d 2,1024;d 3,1024])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(d 0,1024);memory :> bytes(d 1,1024);memory :> bytes(d 2,1024);memory :> bytes(d 3,1024)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let lanes = DEPTH_CONV (fun t -> if is_forall t && rand(lhand(snd(dest_forall t))) = `4`
                                then EXPAND_CASES_CONV t else failwith "not a lane quantifier") in
  let n = mk_small_numeral in
  let lane i = vsubst[n i,`lane:num`;n(1216+704*i),`off:num`] in
  let addr i=lane i `word_add sp (word off):int32` in
  let dest i=mk_var("p"^string_of_int i,`:int32`) in
  let arg i=lane i `seed+2 EXP 512*val((nonce:num->int16) lane)` in
  let state i=mk_var("s"^string_of_int i,`:riscvstate`) in
  let norm=[MULT_CLAUSES;ADD_CLAUSES;WORD_RULE `word_sub (word_add sp (word 3328)) (word 2112):int32=word_add sp (word 1216)`;
            GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let one i =
    let first,last=el i [1,4;6,9;11,15;17,23] in
    RV32_IMAGE_STEPS_TAC exec (first--last) THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE norm (MATCH_MP (SPECL[state last;addr i;arg i] MLDSA_SIGNING_GAMMA1_READ_640) th))) THEN
    REMOVE_THEN ("decode"^string_of_int i) (MP_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV) o REWRITE_RULE norm o
      SPECL[mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state last);list_mk_icomb "mld_shake256_stream" [`66`;arg i]]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec (name_of(state(last+1))) in
  REPEAT GEN_TAC THEN CONV_TAC lanes THEN REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MAP_EVERY(fun i -> ABBREV_TAC(mk_eq(dest i,lane i `(d:num->int32) lane`))) (0--3) THEN
  MAP_EVERY(fun i->
    MP_TAC(SPECL[dest i;addr i;`pc:num`] (el i decoders)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;DISCH_THEN(X_CHOOSE_THEN (mk_var("trace"^string_of_int i,`:(32 address_uarch_event)list`))
       (LABEL_TAC ("decode"^string_of_int i)))]) (0--3) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_poly_uniform_gamma1_19] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
  MLDSA_SPONGE_INIT_TAC [] THEN MAP_EVERY one (0--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_UNPACK  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_unpack_wide "sign_gamma_decode_four_65" 0xcf48 0xd0fc
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_DECODE);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_UNPACK  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_unpack_wide "sign_gamma_decode_four_87" 0x112f4 0x114a8
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_DECODE);;
