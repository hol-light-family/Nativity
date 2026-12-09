(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/unpack_pk_t1_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_shiftl_image_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_pointwise_montgomery_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_caddq_spec.ml";;

let mldsa_verify_internal_row_arithmetic level rows start finish challenge_offset
    decode_entry decode_thm =
  let exec = MLDSA_SIGNING_EXEC
    ("verify_internal_row_arithmetic_" ^ string_of_int level) (start,finish) in
  let specialize tm =
    vsubst [mk_small_numeral rows,`rows:num`;
            mk_small_numeral start,`start:num`;
            mk_small_numeral finish,`finish:num`;
            mk_small_numeral challenge_offset,`challenge_offset:num`;
            mk_small_numeral decode_entry,`decode_entry:num`;
            mk_small_numeral (start + 20),`decode_return:num`] tm in
  prove
 (specialize `!pc sp pk row. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ row<rows /\
    ALL (\r. nonoverlapping r (word pc,libmldsa_size))
      [word_sub sp (word 48),48;word_add sp (word 0x20),1024;word_add sp (word 0x420),1024] /\
    nonoverlapping (word_add sp (word 0x20),1024) (word_add pk (word(32+320*row)),320)
    ==> ?delta. !e key dot cphat cp ms rb.
    ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+start) /\ read SP s = sp /\ read S2 s = pk /\ read S4 s = word row /\
           (!j. j<320 ==> read(memory :> bytes8(word_add (word_add pk (word(32+320*row))) (word j))) s =
                          key(32+320*row+j)) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*j)))) s = dot j) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word challenge_offset)) (word(4*j)))) s = cphat j) /\
           read events s = e)
      (\s. read PC s = word(pc+finish) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x420)) (word(4*j)))) s =
             mld_poly_caddq (mld_poly_invntt_tomont (mld_poly_reduce
               (mld_poly_sub dot (mld_poly_pointwise_montgomery
                 (mld_poly_ntt (mld_poly_shiftl (mld_polyt1_unpack (\k. key(32+320*row+k))))) cphat)))) j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add pk (word(32+320*row)),320;word(pc + rodata_mld_zetas),1024;word_sub sp (word 48),48;
              word_add sp (word 0x20),1024;word_add sp (word 0x420),1024;word_add sp (word challenge_offset),1024]
             [word_sub sp (word 48),48;word_add sp (word 0x20),1024;word_add sp (word 0x420),1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
        memory :> bytes(word_add sp (word 0x20),1024);memory :> bytes(word_add sp (word 0x420),1024)])`,
  let t1 = `word_add sp (word 0x20):int32`
  and w = `word_add sp (word 0x420):int32`
  and c = specialize `word_add sp (word challenge_offset):int32` in
  let unpacked = `mld_polyt1_unpack (\k. key(32+320*row+k))` in
  let shifted = mk_comb(`mld_poly_shiftl`,unpacked) in
  let transformed = mk_comb(`mld_poly_ntt`,shifted) in
  let product = list_mk_comb(`mld_poly_pointwise_montgomery`,[transformed;`cphat:num->int32`]) in
  let difference = list_mk_comb(`mld_poly_sub`,[`dot:num->int32`;product]) in
  let reduced = mk_comb(`mld_poly_reduce`,difference) in
  let inverse = mk_comb(`mld_poly_invntt_tomont`,reduced) in
  let select (name,th) =
    let th = th in
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let call name target first n args =
    RV32_IMAGE_STEPS_TAC exec (first--(first+n-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral target,`target:num`] `word(pc+target):int32`) (first+n) THEN
    MLDSA_SPONGE_CALL_TAC exec name (`read events s`::args) (first+n+1) in
  let imports = [`cp:num`;`ms:num`;`rb:num`] in
  let leaf args = args @ [`pc:num`;`read RA s`] @ imports in
  let ntt args = args @ [`pc:num`] @ imports @ [`sp:int32`;`read RA s`] in
  MAP_EVERY select
   ["shiftl",MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "ntt",MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "pointwise",MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "sub",MLDSA_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "reduce",MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "invntt",MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "caddq",MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC (SPECL [t1;`pk:int32`;`row:num`;`pc:num`;specialize `word(pc+decode_return):int32`]
    decode_thm) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `pk_events:(32 address_uarch_event)list` (LABEL_TAC "decode")) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec (specialize `word(pc+decode_entry):int32`) 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  REMOVE_THEN "decode" (MP_TAC o SPECL (`read events s5`::`key:num->byte`::imports)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s6" THEN
  call "shiftl" (layout "mldsa_poly_shiftl") 7 2 (leaf [t1;unpacked]) THEN
  call "ntt" (layout "mldsa_poly_ntt") 11 2 (ntt [t1;shifted]) THEN
  call "pointwise" (layout "mldsa_poly_pointwise_montgomery") 15 5 (leaf [t1;c;
    transformed;`cphat:num->int32`]) THEN
  call "sub" (layout "mldsa_poly_sub") 22 3 (leaf [w;t1;`dot:num->int32`;product]) THEN
  call "reduce" (layout "mldsa_poly_reduce") 27 2 (leaf [w;difference]) THEN
  call "invntt" (layout "mldsa_poly_invntt_tomont") 31 2 (ntt [w;reduced]) THEN
  call "caddq" (layout "mldsa_poly_caddq") 35 2 (leaf [w;inverse]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC));;

let MLDSA_VERIFY_INTERNAL_65_ROW_ARITHMETIC  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_arithmetic 65 6 0xf744 0xf7bc 0x8020 (layout "mldsa65_unpack_pk_t1")
    MLDSA_NATIVE_UNPACK_PK_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_ROW_ARITHMETIC  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_arithmetic 87 8 0x14050 0x140c8 0xe820 (layout "mldsa87_unpack_pk_t1")
    MLDSA_NATIVE_UNPACK_PK_T1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
