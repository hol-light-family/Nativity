(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_caddq_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_vec_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_hash_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_44_full_spec.ml";;

(* From the nonce computation to the call that samples the challenge.
   Matrix, mask and packed commitment values are all quantified after
   choosing the trace. The 32-byte hash is retained beside the mask. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL  = assuming_proofs (fun () ->
  let y=`mld_sign_y mld_poly_uniform_gamma1_17 seed (4*n)` in
  let w=mk_comb(`mld_sign_w 4 A`,y) in
  let w1=mk_comb(`mld_sign_w1 (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192`,w) in
  let at=vsubst[y,`Y:num->int32`;w,`W:num->int32`;w1,`W1:num->byte`] in
  let exec=MLDSA_SIGNING_EXEC "sign_commitment_44" (0xa258,0xa2d0) in
  let p k=vsubst[mk_small_numeral k,`k:num`] `word_add sp (word k):int32` in
  let ip k=vsubst[mk_small_numeral k,`k:num`] `word(pc+k):int32` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let choose label th args = MP_TAC(SPECL args th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     DISCH_THEN(X_CHOOSE_THEN(mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let call label args next =
    let s=mk_var("s"^string_of_int(next-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL (vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_sign_w] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int next) in
  let jump addr=RV32_JALR_STEP_TAC exec (ip addr) in
  prove(`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !sp pc rb. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_sub sp (word 4464),4464;word_add sp (word 0x7520),0x3720]
                              [word pc,libmldsa_size;ea,el] ==>
      ?delta. !e n seed mu A. n<mld_max_signing_attempts 4 ==>
      let Y = mld_sign_y mld_poly_uniform_gamma1_17 seed (4*n) in
      let W = mld_sign_w 4 A Y in
      let W1 = mld_sign_w1 (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 W in ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
           read PC s=word(pc+0xa238) /\ read SP s=sp /\ read S3 s=word_add sp (word 0x70a0) /\
           read S4 s=word_add sp (word 0x70e0) /\ read S5 s=word n /\
           read(memory :> bytes(word_add sp (word 0x70e0),64)) s=seed /\
           read(memory :> bytes(word_add sp (word 0x70a0),64)) s=mu /\
           (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x3020)) (word(4*i)))) s=A i) /\
           read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc + mldsa44_poly_challenge) /\ read RA s=word(pc+0xa3ac) /\
           C_ARGUMENTS [word_add sp (word 0x7520);word_add sp (word 0xac20)] s /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x9c20)) (word(4*i)))) s=Y i) /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7920)) (word(4*i)))) s=mld_polyvec_map mld_poly_decompose_lo_88 W i) /\
           (!i. i<768 ==> read(memory :> bytes8(word_add (word_add sp (word 0x8920)) (word i))) s=W1 i) /\
           read(memory :> bytes(word_add sp (word 0xac20),32)) s = num_of_bytelist(list_of_seq (mld_sign_ctilde 4 192 mu W1) 32) /\
           read events s=APPEND delta e /\
           memaccess_inbounds delta [word_sub sp (word 4464),4464;word_add sp (word 0x7520),0x3720;
              word_add sp (word 0x70a0),128;word_add sp (word 0x3020),16384;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;
              word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el] [word_sub sp (word 4464),4464;word_add sp (word 0x7520),0x3720])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 4464),4464);memory :> bytes(word_add sp (word 0x7520),0x3720)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h->
      LABEL_TAC "mask-c" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXPAND_MASK) h) THEN
      LABEL_TAC "matrix-c" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) (CONJUNCT1 h)) THEN
      LABEL_TAC "hash-c" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HASH_CHALLENGE_CALL) (CONJUNCT2 h))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    REMOVE_THEN "mask-c" (fun th->choose "mask" th [`sp:int32`;`pc:num`]) THEN
    REMOVE_THEN "matrix-c" (fun th->choose "matrix" th [p 0x7920;p 0x3020;p 0x9c20;p 0x8c20;`pc:num`;`sp:int32`;ip 0xa290]) THEN
    choose "caddq" MLDSA_NATIVE_POLYVECK_CADDQ_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL [p 0x7920;`pc:num`;`sp:int32`;ip 0xa2a4] THEN
    choose "pack" MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
      [p 0x8920;p 0x7920;p 0x8c20;`pc:num`;`sp:int32`;ip 0xa2d0] THEN
    REMOVE_THEN "hash-c" (fun th->choose "hash" th [`pc:num`;`sp:int32`;p 0x70a0;`mc:int32`;`rb:int32`]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    call "mask" [`n:num`;`seed:num`;`rb:int32`] 1 THEN
    RV32_IMAGE_STEPS_TAC exec (2--14) THEN jump
      (layout "mldsa44_polyvec_matrix_pointwise_montgomery_yvec_eager") 15 THEN
    call "matrix" [`A:num->int32`;y;`val(mf:int32)`;`val(rb:int32)`] 16 THEN
    RV32_IMAGE_STEPS_TAC exec (17--20) THEN jump (layout "mldsa44_polyveck_caddq") 21 THEN
    call "caddq" (at `mld_polyvec_map mld_poly_invntt_tomont (mld_polyvec_matrix_pointwise_montgomery 4 A (mld_polyvec_map mld_poly_ntt Y))`::imports) 22 THEN
    RV32_IMAGE_STEPS_TAC exec (23--32) THEN jump
      (layout "mldsa44_polyveck_decompose_pack_w1") 33 THEN call "pack" (w::imports) 34 THEN
    MP_TAC(SPECL [p 0x8920;`768`;`768`;`0`;w1;`s34:riscvstate`] MLDSA_SIGNING_SK_REGION) THEN
    ASM_REWRITE_TAC[mld_sign_w;ARITH;WORD_ADD_0;ADD_CLAUSES;ETA_AX] THEN DISCH_TAC THEN
    call "hash" [`mu:num`;w1] 35 THEN
    RULE_ASSUM_TAC(REWRITE_RULE(map (fun k->WORD_RULE(vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(4464-k),`q:num`]
      `word_sub sp (word k):int32=word_add (word_sub sp (word 4464)) (word q)`)) [16;96;320])) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_w] THEN
    REPEAT CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
