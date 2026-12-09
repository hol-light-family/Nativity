(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let mldsa_signing_challenge_ntt name entry coff tau ctlen =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(entry+20),`finish:num`;n coff,`coff:num`;
    n tau,`tau:num`;n ctlen,`ctlen:num`] in
  prove
 (at `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    ALL (\r. nonoverlapping r (word pc,libmldsa_size)) [word_add sp (word coff),1024;word_sub sp (word 48),48] ==>
    ?delta. !e ct cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=word(pc+entry) /\ read SP s=sp /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word coff)) (word(4*i)))) s =
              mld_poly_challenge tau ctlen (num_of_bytelist(list_of_seq ct ctlen)) i) /\ read events s=e)
      (\s. read PC s=word(pc+finish) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word coff)) (word(4*i)))) s =
              mld_sign_cphat tau ctlen ct i) /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [word_add sp (word coff),1024;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024]
                                    [word_add sp (word coff),1024;word_sub sp (word 48),48])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_add sp (word coff),1024);memory :> bytes(word_sub sp (word 48),48)])`,
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+20) in
  let th=MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  X_CHOOSE_THEN (mk_var("ntt",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "ntt") th THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_ntt):int32` 5 THEN
  MLDSA_SPONGE_CALL_TAC exec "ntt" [`read events s`;at `word_add sp (word coff):int32`;at `mld_poly_challenge tau ctlen (num_of_bytelist(list_of_seq ct ctlen))`;
                                     `pc:num`;`cp:num`;`ms:num`;`rb:num`;`sp:int32`;`read RA s`] 6 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_cphat] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
