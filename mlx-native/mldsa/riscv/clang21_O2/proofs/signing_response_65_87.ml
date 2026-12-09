(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_rows_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_call_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_response_bytes_65_87_spec.ml";;

let mldsa_sign_wide_response_stmt at = at
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
  !pc sp sig rb dx db. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
   aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
   PAIRWISE nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 64),64] /\
   ALLPAIRS nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 64),64] [word pc,libmldsa_size;ea,el] ==>
  ?delta. !e c y w B s1hat s2hat t0hat cp.
    let z=mld_sign_z s1hat cp y in
    let r=mld_sign_r0 mld_poly_decompose_lo_32 w s2hat cp in
    let h=mld_sign_ct0 t0hat cp in
    let x=mld_sign_hint_x k mld_poly_decompose_lo_32 w s2hat t0hat cp in
    mld_sign_rej k l zbound rbound 261888 cap mld_polyvec_make_hint_32 z r h x B=tag /\
    (gates<=tag ==> dx=x /\ db=B) ==>
    ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sig /\ read S4 s=word zbound /\
          read S5 s=word rbound /\ read S2 s=word 0x40000 /\
          read mureg s=word_add sp (word muoff) /\ read lanesreg s=(word l:int32) /\
          (!i. i<kwords ==> read(memory :> bytes32(word_add (word_add sp (word 0x20)) (word(4*i)))) s=s2hat i) /\
          (!i. i<kwords ==> read(memory :> bytes32(word_add (word_add sp (word t0off)) (word(4*i)))) s=t0hat i) /\
          (!i. i<lwords ==> read(memory :> bytes32(word_add (word_add sp (word s1off)) (word(4*i)))) s=s1hat i) /\
          (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*i)))) s=cp i) /\
          (!i. i<kwords ==> read(memory :> bytes32(word_add (word_add sp (word low)) (word(4*i)))) s=mld_polyvec_map mld_poly_decompose_lo_32 w i) /\
          (!i. i<highbytes ==> read(memory :> bytes8(word_add (word_add sp (word high)) (word i))) s=B i) /\
          (!i. i<lwords ==> read(memory :> bytes32(word_add (word_add sp (word yoff)) (word(4*i)))) s=y i) /\
          read(memory :> bytes(word_add sp (word coff),clen)) s=c /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+next) /\ read status s=(if tag=success then word 0:int32 else word 0xffffffff) /\
          read mureg s=word_add sp (word muoff) /\
          (tag=success ==> rv32_mldsa_wide_response_bytes k l clen cap sig c z x B s) /\ read events s=APPEND delta e /\
          memaccess_inbounds delta [sp,framebytes;sig,sigbytes;word_sub sp (word 64),64;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
           [sig,sigbytes;word_add sp (word start),span;word_sub sp (word 64),64])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S6;S7;S8;S9;S10] ,,
      MAYCHANGE [memory :> bytes(sig,sigbytes);memory :> bytes(word_add sp (word start),span);memory :> bytes(word_sub sp (word 64),64)])`;;

let mldsa_sign_wide_response_layout k l clen cap zbound rbound entry next start =
  let n=mk_small_numeral and gates=l+2*k in
  let low=start+2048 and high=start+2048+1024*k in
  let yoff=high+128*k+1024*l and coff=high+128*k+2048*l in
  let mr,st,lim=if k=6 then `S6`,`S7`,`S11` else `S10`,`S6`,`S3` in
  vsubst[n k,`k:num`;n l,`l:num`;n clen,`clen:num`;n cap,`cap:num`;n zbound,`zbound:num`;n rbound,`rbound:num`;
    n gates,`gates:num`;n(gates+1),`success:num`;n entry,`entry:num`;n next,`next:num`;n start,`start:num`;
    n(coff+clen-start),`span:num`;n(coff+clen),`framebytes:num`;n(clen+640*l+cap+k),`sigbytes:num`;
    n(256*k),`kwords:num`;n(256*l),`lwords:num`;n(128*k),`highbytes:num`;n(start-128),`muoff:num`;
    n(start+1024),`choff:num`;n low,`low:num`;n high,`high:num`;n yoff,`yoff:num`;n coff,`coff:num`;
    n(32+1024*k),`t0off:num`;n(32+2048*k),`s1off:num`;mr,`mureg:(riscvstate,int32)component`;
    st,`status:(riscvstate,int32)component`;lim,`lanesreg:(riscvstate,int32)component`];;

let mldsa_sign_wide_response_path k l clen cap zbound rbound entry next start zrows hrows finish reset checks tag =
  let n=mk_small_numeral and gates=l+2*k in
  let t0off=32+1024*k and s1off=32+2048*k and lowoff=start+2048 in
  let yoff=lowoff+1152*k+1024*l in
  let at=mldsa_sign_wide_response_layout k l clen cap zbound rbound entry next start in
  let exec=MLDSA_SIGNING_EXEC ("sign_response_"^string_of_int k) (entry,entry+4) in
  let stmt=vsubst[n tag,`tag:num`] (mldsa_sign_wide_response_stmt at) in
  let choose label=X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label) in
  let select label th args=MP_TAC(SPECL args th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;DISCH_THEN(choose label)] in
  let call label j args=let s=mk_var("s"^string_of_int(j-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let offsets base=map(fun j->WORD_RULE(vsubst[n base,`b:num`;n(1024*j),`k:num`;n(base+1024*j),`r:num`]
    `word_add (word_add sp (word b)) (word (k+4*i)):int32=word_add (word_add sp (word r)) (word(4*i))`)) (1--(k-1)) in
  let rows=flat(map offsets [0x20;t0off;s1off;lowoff;yoff]) in
  let low=map(fun j->REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (SPECL [`mld_poly_decompose_lo_32`;`w:num->int32`;n j] MLD_POLYVEC_MAP_COEFF))) (0--(k-1)) in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    USE_THEN "ext" (fun th->select "z" (MATCH_MP (SPEC_ALL(el (min tag l) zrows)) (CONJUNCT1 th))
      [`pc:num`;`sp:int32`;`sig:int32`;`val(mf:int32)`;`rb:num`]) THEN
    (if tag<l then ALL_TAC else
      USE_THEN "ext" (fun th->select "rows" (MATCH_MP (SPEC_ALL(el (min (tag-l) (2*k)) hrows)) (CONJUNCT1 th))
        [`pc:num`;`sp:int32`;`val(mf:int32)`;`rb:num`]) THEN
      (if tag<gates then ALL_TAC else USE_THEN "ext" (fun h->select "encode" (MATCH_MP (SPEC_ALL finish) h)
         [`pc:num`;`sp:int32`;`sig:int32`;`dx:num->int32`;`db:num->byte`]))) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (el tag checks)) THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`rb:num`] [] THEN
    let memory_rule conv th=if vfree_in `s0:riscvstate` (concl th) then conv th else th in
    REPEAT(FIRST [POLYVEC_SPLIT_TAC k;POLYVEC_SPLIT_TAC l]) THEN RULE_ASSUM_TAC(memory_rule (REWRITE_RULE rows)) THEN
    let poly=map (fun j->REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE (DEPTH_CONV NUM_MULT_CONV)
      (REWR_CONV mld_poly_of (mk_comb(`mld_poly_of (v:num->int32)`,n j))))) (0--(k-1)) in
    RULE_ASSUM_TAC(memory_rule (SIMP_RULE (map (REWRITE_RULE poly) low))) THEN
    (let call_norm label k args=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
       RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
       REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
       ASM_REWRITE_TAC(MAYCHANGE_REGS_PERMITTED_BY_ABI::poly) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) in
     call_norm "z" 1 [`s1hat:num->int32`;`cp:num->int32`;`y:num->int32`] THEN
     (if tag<l then ALL_TAC else call_norm "rows" 2 [`w:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;`cp:num->int32`] THEN
        ((if tag<gates then ALL_TAC else call "encode" 3 [`c:num`;`rb:num`]) THEN
         let j=if tag<gates then 2 else 3 in let state=mk_var("s"^string_of_int j,`:riscvstate`) in
         MP_TAC(SPECL [`pc:num`;`sp:int32`;mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state)] reset) THEN
         ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(j+1))))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub sp (word 48):int32=word_add (word_sub sp (word 64)) (word 16)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[rv32_mldsa_wide_response_bytes;mld_pack_hints_ret;ARITH] THEN REPEAT CONJ_TAC THENL
    ((if tag=gates+1 then [X_GEN_TAC `row:num` THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN (list_mk_disj(map (fun j->mk_eq(`row:num`,n j)) (0--(l-1)))) MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_SIMP_TAC[]] else []) @
      [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let mldsa_sign_wide_response all stmt paths =
  let tag=`tag:num` in
  let at=vsubst[mk_small_numeral all,`last:num`;mk_small_numeral(all+1),`count:num`] in
  let bound=at `tag<=last` in
  let strict=ARITH_RULE(at `tag<=last <=> tag<count`) in
  let enumerate=EXPAND_CASES_CONV (at `!tag. tag<count ==> (P:num->bool) tag`) in
  let cases=BETA_RULE (INST [mk_abs(tag,stmt),`P:num->bool`] enumerate) in
  prove(mk_forall(tag,mk_imp(bound,stmt)),
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [strict] THEN
    CONV_TAC (REWR_CONV cases) THEN
    REPEAT CONJ_TAC THENL map ACCEPT_TAC paths);;
