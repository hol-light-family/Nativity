(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_rows_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_44_spec.ml";;

let rv32_mldsa44_response_bytes = new_definition
 `rv32_mldsa44_response_bytes sig c z x B s <=>
    read(memory :> bytes(sig,32)) s=c /\
    (!row j. row<4 /\ j<576 ==> read(memory :> bytes8(word_add (word_add sig (word(32+576*row))) (word j))) s=
                                 mld_polyz_pack_17 (z row) j) /\
    (!j. j<84 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word j))) s=
                  mld_pack_hints 80 4 (mld_polyvec_make_hint_88 x B) j)`;;

let mldsa_sign44_response_stmt =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
  !pc sp sig rb dx db. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
   aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
   PAIRWISE nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] /\
   ALLPAIRS nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] [word pc,libmldsa_size;ea,el] ==>
  ?delta. !e c y w B s1hat s2hat t0hat cp.
    let z=mld_sign_z s1hat cp y in
    let r=mld_sign_r0 mld_poly_decompose_lo_88 w s2hat cp in
    let h=mld_sign_ct0 t0hat cp in
    let x=mld_sign_hint_x 4 mld_poly_decompose_lo_88 w s2hat t0hat cp in
    mld_sign_rej 4 4 130994 95154 95232 80 mld_polyvec_make_hint_88 z r h x B=tag /\
    (12<=tag ==> dx=x /\ db=B) ==>
    ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) rb) /\
          read PC s=word(pc+0xa3c0) /\ read SP s=sp /\ read S1 s=sig /\ read S6 s=word 130994 /\
          read S3 s=word_add sp (word 0x70a0) /\ read S4 s=word_add sp (word 0x70e0) /\ read S11 s=word_add sp (word 0x2420) /\
          read(memory :> bytes32(word_add sp (word 28))) s=word 95154 /\
          read(memory :> bytes32(word_add sp (word 24))) s=word_add sp (word 0x2820) /\
          read(memory :> bytes32(word_add sp (word 20))) s=word_add sp (word 0xa420) /\
          read(memory :> bytes32(word_add sp (word 16))) s=word_add sp (word 0x2c20) /\
          read(memory :> bytes32(word_add sp (word 12))) s=word_add sp (word 0xa820) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x20)) (word(4*i)))) s=s2hat i) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x1020)) (word(4*i)))) s=t0hat i) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x2020)) (word(4*i)))) s=s1hat i) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*i)))) s=cp i) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7920)) (word(4*i)))) s=mld_polyvec_map mld_poly_decompose_lo_88 w i) /\
          (!i. i<768 ==> read(memory :> bytes8(word_add (word_add sp (word 0x8920)) (word i))) s=B i) /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x9c20)) (word(4*i)))) s=y i) /\
          read(memory :> bytes(word_add sp (word 0xac20),32)) s=c /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+0xa918) /\ read S10 s=(if tag=13 then word 0 else word 0xffffffff) /\
          read S3 s=word_add sp (word 0x70a0) /\ read S4 s=word_add sp (word 0x70e0) /\ read S11 s=word_add sp (word 0x2420) /\
          (tag=13 ==> rv32_mldsa44_response_bytes sig c z x B s) /\ read events s=APPEND delta e /\
          memaccess_inbounds delta [sp,0xac40;sig,2420;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
           [sig,2420;word_add sp (word 0x7120),15136;word_sub sp (word 48),48])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S10;S11] ,,
      MAYCHANGE [memory :> bytes(sig,2420);memory :> bytes(word_add sp (word 0x7120),15136);memory :> bytes(word_sub sp (word 48),48)])`;;

let mldsa_sign44_response_path tag =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC "sign_response_44" (0xa3c0,0xa3c4) in
  let stmt=vsubst[n tag,`tag:num`] mldsa_sign44_response_stmt in
  let choose label=X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label) in
  let select label th args=MP_TAC(SPECL args th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN(choose label)] in
  let call label j args=let s=mk_var("s"^string_of_int(j-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let offsets base=map(fun j->WORD_RULE(vsubst[n base,`b:num`;n(1024*j),`k:num`;n(base+1024*j),`r:num`]
    `word_add (word_add sp (word b)) (word (k+4*i)):int32=word_add (word_add sp (word r)) (word(4*i))`)) (1--3) in
  let rows=flat(map offsets [0x20;0x1020;0x2020;0x7920;0x9c20]) in
  let low=map(fun j->REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (SPECL [`mld_poly_decompose_lo_88`;`w:num->int32`;n j] MLD_POLYVEC_MAP_COEFF))) (0--3) in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    USE_THEN "ext" (fun th->select "z" (MATCH_MP (SPEC_ALL(el (min tag 4) MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z_ROWS)) (CONJUNCT1 th))
      [`pc:num`;`sp:int32`;`sig:int32`;`val(mf:int32)`;`rb:num`]) THEN
    (if tag<4 then ALL_TAC else
      USE_THEN "ext" (fun th->select "rows" (MATCH_MP (SPEC_ALL(el (min (tag-4) 8) MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROWS)) (CONJUNCT1 th))
        [`pc:num`;`sp:int32`;`val(mf:int32)`;`rb:num`]) THEN
      (if tag<12 then choose "reject" (SPECL[`pc:num`;`sp:int32`] MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NORM_REJECT_TO_CLEAR)
       else USE_THEN "ext" (fun h->select "encode" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_FINISH_HINTS) h)
         [`pc:num`;`sp:int32`;`sig:int32`;`dx:num->int32`;`db:num->byte`]))) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (el tag MLDSA_SIGN44_REACHED_CHECKS)) THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`rb:num`] [] THEN
    let memory_rule conv th=if vfree_in `s0:riscvstate` (concl th) then conv th else th in
    REPEAT(POLYVEC_SPLIT_TAC 4) THEN RULE_ASSUM_TAC(memory_rule (REWRITE_RULE rows)) THEN
    let poly=map (fun j->REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE (DEPTH_CONV NUM_MULT_CONV)
      (REWR_CONV mld_poly_of (mk_comb(`mld_poly_of (v:num->int32)`,n j))))) (0--3) in
    RULE_ASSUM_TAC(memory_rule (SIMP_RULE (map (REWRITE_RULE poly) low))) THEN
    (let call_norm label k args=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
       RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
       REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
       ASM_REWRITE_TAC(MAYCHANGE_REGS_PERMITTED_BY_ABI::poly) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) in
     call_norm "z" 1 [`s1hat:num->int32`;`cp:num->int32`;`y:num->int32`] THEN
     (if tag<4 then ALL_TAC else call_norm "rows" 2 [`w:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;`cp:num->int32`] THEN
        (if tag<12 then call "reject" 3 [`word 0:int32`] else call "encode" 3 [`c:num`;`rb:num`]))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[rv32_mldsa44_response_bytes;mld_pack_hints_ret;ARITH] THEN REPEAT CONJ_TAC THENL
    ((if tag=13 then [X_GEN_TAC `row:num` THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `row=0 \/ row=1 \/ row=2 \/ row=3` MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_SIMP_TAC[]] else []) @
      [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE_PATHS  = assuming_proofs (fun () ->
  map mldsa_sign44_response_path (0--13));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE  = assuming_proofs (fun () ->
  let tag=`tag:num` in
  let cases=ARITH_RULE(mk_imp(`tag<=13`,list_mk_disj(map(fun n->mk_eq(tag,mk_small_numeral n)) (0--13)))) in
  prove(mk_forall(tag,mk_imp(`tag<=13`,mldsa_sign44_response_stmt)),GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP cases) THEN
    FIRST(map ACCEPT_TAC MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE_PATHS)));;
