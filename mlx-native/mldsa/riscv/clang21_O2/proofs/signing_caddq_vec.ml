(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_caddq_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_signing_vec_caddq rows entry sites preserved =
  let at=vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral(256*rows),`words:num`;
    mk_small_numeral(1024*rows),`size:num`] in
  prove
 (at `!a pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [word_sub stackpointer (word 16),16;a,size;word pc,libmldsa_size] ==>
    ?delta. !e x cp ms rb.
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\ C_ARGUMENTS [a] s /\
            (!i. i<words ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s = e)
       (\s. read PC s = ra /\
            (!i. i<words ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_polyvec_map mld_poly_caddq x i) /\
            read events s = APPEND delta e /\ memaccess_inbounds delta [a,size;word_sub stackpointer (word 16),16]
                                                                   [a,size;word_sub stackpointer (word 16),16])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(a,size);memory :> bytes(word_sub stackpointer (word 16),16)])`,
  let exec=MLDSA_SIGNING_EXEC ("sign_vec_caddq_"^string_of_int rows) (entry,entry+last sites+4) in
  let full=MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let maps=List.init rows (fun j -> REWRITE_RULE[mld_poly_of;ADD_CLAUSES;MULT_CLAUSES;ETA_AX]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
      (SPECL [`mld_poly_caddq`;`x:num->int32`;mk_small_numeral j] MLD_POLYVEC_MAP_COEFF))) in
  X_CHOOSE_THEN (mk_var("callee",type_of(fst(dest_exists(concl full))))) (LABEL_TAC "callee") full THEN
  MAP_EVERY X_GEN_TAC [`a:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32=sp`;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC preserved THEN POLYVEC_SPLIT_TAC rows THEN RULE_ASSUM_TAC(REWRITE_RULE(mldsa_vec_word_offsets rows)) THEN
  RV32_POLYVEC_IMAGE_STEPS_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS exec
    (layout "mldsa_poly_caddq") sites (fun j ->
    let data=if j=0 then `x:num->int32` else vsubst[mk_small_numeral(256*j),`k:num`] `\i. (x:num->int32)(k+i)` in
    [`read events s`;`read A0 s`;data;`pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`]) THEN
  REPEAT CONJ_TAC THENL
   [POLYVEC_JOIN_TAC rows THEN ASM_SIMP_TAC(maps @ mldsa_vec_word_offsets rows) THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[];
    MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
