(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Each proof uses an execution rule for the actual call-site slice.  The
   challenge calls use three argument setup instructions before AUIPC;
   the T1 calls use one. *)
let mldsa_verify_internal_65_87_ntt name start polyarg setup =
  let n = mk_small_numeral in
  let at = vsubst[n start,`entry:num`; n(start+4*(setup+1)),`finish:num`;
                  n polyarg,`off:num`] in
  let exec = MLDSA_SIGNING_EXEC name (start,start+4*(setup+1)) in
  prove
  (at `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    ALL (\r. nonoverlapping r (word pc,libmldsa_size))
        [word_add sp (word off),1024;word_sub sp (word 48),48]
    ==> ?delta. !e x cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word off)) (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+finish) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word off)) (word(4*i)))) s =
                        mld_poly_ntt x i) /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_add sp (word off),1024;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024]
             [word_add sp (word off),1024;word_sub sp (word 48),48])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
       [memory :> bytes(word_add sp (word off),1024);memory :> bytes(word_sub sp (word 48),48)])`,
  let th = MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  X_CHOOSE_THEN (mk_var("ntt",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "ntt") th THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--setup) THEN
  RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_ntt):int32` (setup+1) THEN
  MLDSA_SPONGE_CALL_TAC exec "ntt"
   [`read events s`;at `word_add sp (word off):int32`;`x:num->int32`;
    `pc:num`;`cp:num`;`ms:num`;`rb:num`;`sp:int32`;`read RA s`] (setup+2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_65_87_ntt "verify_internal_65_challenge_ntt"
    0xf6f8 0x8020 4);;

let MLDSA_VERIFY_INTERNAL_65_T1_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_65_87_ntt "verify_internal_65_t1_ntt"
    0xf764 0x20 2);;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_65_87_ntt "verify_internal_87_challenge_ntt"
    0x14004 0xe820 4);;

let MLDSA_VERIFY_INTERNAL_87_T1_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_65_87_ntt "verify_internal_87_t1_ntt"
    0x14070 0x20 2);;
