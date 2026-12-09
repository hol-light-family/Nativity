(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_call_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_clear_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_response_65_87.ml";;

let rv32_mldsa_wide_attempt_inputs = new_definition
 `rv32_mldsa_wide_attempt_inputs k l zbound rbound sp sig A s1hat s2hat t0hat seed mu s <=>
   let t0off=32+1024*k in let s1off=t0off+1024*k in let matoff=s1off+1024*l in
   let muoff=matoff+1024*k*l+128 in
   read SP s=sp /\ read S1 s=sig /\ read S2 s=word 0x40000 /\ read S4 s=word zbound /\ read S5 s=word rbound /\
   read (if l=5 then S11 else S3) s=word l /\ read (if l=5 then S6 else S10) s=word_add sp (word muoff) /\
   (l=5 ==> read(memory :> bytes32(word_add sp (word 28))) s=word 6144) /\
   read(memory :> bytes(word_add sp (word muoff),64)) s=mu /\
   read(memory :> bytes(word_add sp (word(muoff+64)),64)) s=seed /\
   (!i. i<256*l ==> read(memory :> bytes32(word_add (word_add sp (word s1off)) (word(4*i)))) s=s1hat i) /\
   (!i. i<256*k ==> read(memory :> bytes32(word_add (word_add sp (word 32)) (word(4*i)))) s=s2hat i) /\
   (!i. i<256*k ==> read(memory :> bytes32(word_add (word_add sp (word t0off)) (word(4*i)))) s=t0hat i) /\
   (!i. i<256*k*l ==> read(memory :> bytes32(word_add (word_add sp (word matoff)) (word(4*i)))) s=A i)`;;

let mldsa_sign_wide_attempt k l clen tau cap zbound rbound head entry ret start
    commit challenge clear response_stmt encoding =
  let n=mk_small_numeral and gates=l+2*k in
  let high=start+2048+1024*k in let coff=high+128*k+2048*l in
  let params=vsubst[n k,`k:num`;n l,`l:num`;n clen,`clen:num`;n tau,`tau:num`;n cap,`cap:num`;
    n zbound,`zbound:num`;n rbound,`rbound:num`;n entry,`entry:num`;n ret,`ret:num`;
    n start,`start:num`;n(start+1024),`choff:num`;n high,`high:num`;n(128*k),`highbytes:num`;
    n coff,`coff:num`;n(coff+clen),`framebytes:num`;n(coff+clen-start),`span:num`;
    n(clen+640*l+cap+k),`sigbytes:num`;n(clen+640*l),`hoff:num`;n gates,`gates:num`;n(gates+1),`success:num`] in
  let y=(params `mld_sign_y mld_poly_uniform_gamma1_19 seed (l*n)`) in
  let w=mk_comb((params `mld_sign_w l A`),y) in
  let w1=mk_comb(`mld_sign_w1 (mld_polyw1_pack_32 o mld_poly_decompose_hi_32) 128`,w) in
  let hw1=mk_comb((params `mld_sign_hint_w1 k 128`),w1) and ct=mk_comb((params `mld_sign_ctilde k 128 mu`),w1) in
  let cp=mk_comb((params `mld_sign_cphat tau clen`),ct) and c=mk_comb((params `\ct:num->byte. num_of_bytelist(list_of_seq ct clen)`),ct) |> rhs o concl o BETA_CONV in
  let z=mk_comb(mk_comb(`mld_sign_z s1hat`,cp),y) in
  let hx=mk_comb(mk_comb(mk_comb((params `mld_sign_hint_x k mld_poly_decompose_lo_32`),w),`s2hat:num->int32`),`t0hat:num->int32`) in
  let x=mk_comb(hx,cp) in
  let at tm=vsubst[y,`Y:num->int32`;w,`W:num->int32`;w1,`W1:num->byte`;hw1,`B:num->byte`;
                c,`c:num`;ct,`ct:num->byte`;cp,`cp:num->int32`;z,`z:num->num->int32`;x,`x:num->int32`] (params tm) in
  let exec=MLDSA_SIGNING_EXEC ("sign_attempt_"^string_of_int k) (head,head+4) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let choose label=X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label) in
  let layout=ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let select label th args=MP_TAC(SPECL args th) THEN ANTS_TAC THENL [layout;DISCH_THEN(choose label)] in
  let call label j args=let s=mk_var("s"^string_of_int(j-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let target=params `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !sp sig pc rb C tag dx db. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      PAIRWISE nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480] /\
      ALLPAIRS nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480] [word pc,libmldsa_size;ea,el] /\
      tag<=success /\ rv32_mldsa_sign_sampler_at entry ret choff coff tau clen pc sp mc mf rb ea el ev C ==>
   ?delta. !e n seed mu A s1hat s2hat t0hat. n<mld_max_signing_attempts l /\
     mld_sign_attempt_declass k l clen tau mld_poly_uniform_gamma1_19 zbound rbound 261888
       (mld_polyw1_pack_32 o mld_poly_decompose_hi_32) 128 mld_poly_decompose_lo_32 mld_polyvec_make_hint_32 cap
       A s1hat s2hat t0hat mu seed (l*n)=(C,tag,dx,db) ==> ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          rv32_mldsa_wide_loop_head l pc sp n e s /\ rv32_mldsa_wide_attempt_inputs k l zbound rbound sp sig A s1hat s2hat t0hat seed mu s /\
          read(memory :> bytes(ea,el)) s=ev)
     (\s. rv32_mldsa_wide_loop_test l pc sp n (~((tag:num)=success)) (APPEND delta e) s /\
          rv32_mldsa_wide_attempt_inputs k l zbound rbound sp sig A s1hat s2hat t0hat seed mu s /\
          ((tag:num)=success ==> read(memory :> bytes(sig,sigbytes)) s=num_of_bytelist(list_of_seq
            (mld_sign_attempt_sig k l clen tau mld_poly_uniform_gamma1_19 mld_polyz_pack_19 640
              (mld_polyw1_pack_32 o mld_poly_decompose_hi_32) 128 mld_poly_decompose_lo_32 mld_polyvec_make_hint_32 cap
              A s1hat s2hat t0hat mu seed (l*n)) sigbytes)) /\
          memaccess_inbounds delta [sig,sigbytes;sp,framebytes;word_sub sp (word 4480),4480;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                                    word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                                   [sig,sigbytes;word_add sp (word start),span;word_sub sp (word 4480),4480])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S6;S7;S8;S9;S10] ,,
      MAYCHANGE [memory :> bytes(sig,sigbytes);memory :> bytes(word_add sp (word start),span);memory :> bytes(word_sub sp (word 4480),4480)])` in
  prove(mk_imp(response_stmt,target),DISCH_THEN(fun response ->
   REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
   USE_THEN "ext" (fun h->select "commit" (MATCH_MP (SPEC_ALL commit) h)
     [`sp:int32`;`pc:num`;`rb:int32`]) THEN
   select "challenge" challenge
     [`pc:num`;`sp:int32`;`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`;`C:num`] THEN
   USE_THEN "ext" (fun h->select "response" (MATCH_MP (SPEC_ALL(MATCH_MP
     (SPEC `tag:num` response) (ASSUME (params `tag<=success`)))) h)
     [`pc:num`;`sp:int32`;`sig:int32`;`val(rb:int32)`;`dx:num->int32`;`db:num->byte`]) THEN
   USE_THEN "ext" (fun h->select "clear" (MATCH_MP (SPEC_ALL clear) (CONJUNCT2 h))
      [`pc:num`;`sp:int32`]) THEN
   META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[mld_sign_attempt_declass;LET_DEF;LET_END_DEF;PAIR_EQ;ARITH] THEN STRIP_TAC THEN
   SUBGOAL_THEN(at `gates<=tag ==> dx=(x:num->int32) /\ db=(B:num->byte)`) ASSUME_TAC THENL
    [DISCH_TAC THEN W(fun (asl,_)->let eq v=find (fun h->is_eq(concl h) && rhs(concl h)=v) (map snd asl) in
      let component v=SYM(REWRITE_RULE[eq `tag:num`;ASSUME (params `gates<=tag`)] (eq v)) in
      ACCEPT_TAC(CONJ (component `dx:num->int32`) (component `db:num->byte`)));ALL_TAC] THEN
   REWRITE_TAC[rv32_mldsa_wide_loop_head;rv32_mldsa_wide_loop_test;rv32_mldsa_wide_loop_local;rv32_mldsa_wide_attempt_inputs;LET_DEF;LET_END_DEF;ARITH;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   MLDSA_SPONGE_INIT_TAC ~imports [] THEN
   FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
   call "commit" 1 [`n:num`;`seed:num`;`mu:num`;`A:num->int32`] THEN
   call "challenge" 2 [ct] THEN
   SUBGOAL_THEN (at `!j. j<highbytes ==> read(memory :> bytes8(word_add (word_add sp (word high)) (word j))) s2=B j`)
     ASSUME_TAC THENL [ASM_SIMP_TAC[mld_sign_hint_w1;ARITH];ALL_TAC] THEN
   call "response" 3 [`C:num`;y;w;hw1;`s1hat:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;cp] THEN
   SUBGOAL_THEN (at `(tag:num)=success ==> read(memory :> bytes(sig,sigbytes)) s3=num_of_bytelist(list_of_seq
     (\t. if t<clen then ct t else if t<hoff then mld_polyvec_pack 640 mld_polyz_pack_19 (mld_polyvec z) (t-clen)
          else mld_pack_hints cap k (mld_polyvec_make_hint_32 x B) (t-hoff)) sigbytes)`) ASSUME_TAC THENL
    [DISCH_TAC THEN MATCH_MP_TAC encoding THEN ASM_SIMP_TAC[ETA_AX];ALL_TAC] THEN
   REMOVE_THEN "clear" (MP_TAC o SPECL[`read events s3`;`word n:int32`;params `if (tag:num)=success then word 0:int32 else word 0xffffffff`]) THEN
   ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   DISCH_THEN(fun th->let args=snd(strip_comb(concl th)) in let s,body=dest_abs(el 2 args) in
     let keep=filter (fun q->not(is_comb(concl q) && name_of(fst(strip_comb(concl q)))="aligned_bytes_loaded")) (CONJUNCTS(ASSUME body)) in
     let out=end_itlist CONJ keep in let rule=ISPECL[el 1 args;el 3 args;el 2 args;mk_abs(s,concl out)] ENSURES_POSTCONDITION_THM in
     MP_TAC(MATCH_MP (BETA_RULE(INST[`riscv`,mk_var("step",type_of `riscv`)] rule)) (CONJ (GEN s (DISCH body out)) th))) THEN
   RISCV_BIGSTEP_TAC exec "s4" THEN
   RULE_ASSUM_TAC(REWRITE_RULE(map (fun k->WORD_RULE(vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(4480-k),`q:num`]
     `word_sub sp (word k):int32=word_add (word_sub sp (word 4480)) (word q)`)) [64;752])) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_attempt_sig;LET_DEF;LET_END_DEF;ARITH;COND_SWAP] THEN
   CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
