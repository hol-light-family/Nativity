(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_declassified_loop_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_65_87.ml";;

let rv32_mldsa_wide_iteration_data = new_definition
 `rv32_mldsa_wide_iteration_data k l zbound rbound pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s <=>
  ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(rb:int32))) /\
  rv32_mldsa_wide_attempt_inputs k l zbound rbound sp sig A s1hat s2hat t0hat seed mu s /\ read(memory :> bytes(ea,el)) s=ev`;;

let rv32_mldsa_wide_loop_live = new_definition
 `rv32_mldsa_wide_loop_live sigbytes data last ok sig answer past rs ws i s <=>
    data s /\ (i=SUC last /\ ok ==> read(memory :> bytes(sig,sigbytes)) s=answer) /\ memaccess_inbounds (past i) rs ws`;;

let mldsa_sign_wide_decision_preserves k l zbound rbound sigbytes =
  let n=mk_small_numeral in
  let at=vsubst[n k,`k:num`;n l,`l:num`;n zbound,`zbound:num`;n rbound,`rbound:num`;n sigbytes,`sigbytes:num`] in
  prove(at `!pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s s'.
    rv32_mldsa_wide_retry_frame l s s' ==>
    (rv32_mldsa_wide_iteration_data k l zbound rbound pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s' <=>
     rv32_mldsa_wide_iteration_data k l zbound rbound pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s) /\
    read(memory :> bytes(sig,sigbytes)) s'=read(memory :> bytes(sig,sigbytes)) s`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_wide_retry_frame;ARITH;MAYCHANGE;SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN BETA_TAC THEN REWRITE_TAC[ASSIGNS_THM;LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rv32_mldsa_wide_iteration_data;rv32_mldsa_wide_attempt_inputs;LET_DEF;LET_END_DEF;ARITH;
                MLDSA_NATIVE_CLANG21_O2_IMAGE_READS;READ_COMPONENT_COMPOSE] THEN
    CONV_TAC(DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV) THEN REWRITE_TAC[]);;

let MLDSA_SIGN65_DECISION_PRESERVES  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision_preserves 6 5 524092 261692 3309);;

let MLDSA_SIGN87_DECISION_PRESERVES  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision_preserves 8 7 524168 261768 4627);;

let mldsa_sign_wide_decision_bounds l sigbytes framebytes =
  let n=mk_small_numeral in
  prove(vsubst[n l,`l:num`;n sigbytes,`sigbytes:num`;n framebytes,`framebytes:num`]
   `!pc sp i r sig ea el ws. memaccess_inbounds (rv32_mldsa_wide_decision_events l pc sp i r)
    [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;
     word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el] ws`,
   REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_wide_decision_events;LET_DEF;LET_END_DEF;ARITH] THEN
   REPEAT COND_CASES_TAC THEN REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SIGN65_DECISION_BOUNDS  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision_bounds 5 3309 0x10850);;

let MLDSA_SIGN87_DECISION_BOUNDS  = assuming_proofs (fun () ->
  mldsa_sign_wide_decision_bounds 7 4627 0x1a160);;
