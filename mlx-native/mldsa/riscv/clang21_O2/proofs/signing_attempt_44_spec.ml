(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_commitment_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_call_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_candidate_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_clear_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_44_spec.ml";;

let rv32_mldsa44_attempt_inputs = new_definition
 `rv32_mldsa44_attempt_inputs sp sig A s1hat s2hat t0hat seed mu s <=>
    read SP s=sp /\ read S1 s=sig /\ read S3 s=word_add sp (word 0x70a0) /\ read S4 s=word_add sp (word 0x70e0) /\
    read S6 s=word 130994 /\ read S8 s=word_add sp (word 0xac3c) /\ read S11 s=word_add sp (word 0x2420) /\
    read(memory :> bytes32(word_add sp (word 28))) s=word 95154 /\
    read(memory :> bytes32(word_add sp (word 24))) s=word_add sp (word 0x2820) /\
    read(memory :> bytes32(word_add sp (word 20))) s=word_add sp (word 0xa420) /\
    read(memory :> bytes32(word_add sp (word 16))) s=word_add sp (word 0x2c20) /\
    read(memory :> bytes32(word_add sp (word 12))) s=word_add sp (word 0xa820) /\
    read(memory :> bytes(word_add sp (word 0x70a0),64)) s=mu /\
    read(memory :> bytes(word_add sp (word 0x70e0),64)) s=seed /\
    (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x2020)) (word(4*i)))) s=s1hat i) /\
    (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x20)) (word(4*i)))) s=s2hat i) /\
    (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x1020)) (word(4*i)))) s=t0hat i) /\
    (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x3020)) (word(4*i)))) s=A i)`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ATTEMPT  = assuming_proofs (fun () ->
  let y=`mld_sign_y mld_poly_uniform_gamma1_17 seed (4*n)` in
  let w=mk_comb(`mld_sign_w 4 A`,y) in
  let w1=mk_comb(`mld_sign_w1 (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192`,w) in
  let hw1=mk_comb(`mld_sign_hint_w1 4 192`,w1) and ct=mk_comb(`mld_sign_ctilde 4 192 mu`,w1) in
  let cp=mk_comb(`mld_sign_cphat 39 32`,ct) and c=mk_comb(`\ct:num->byte. num_of_bytelist(list_of_seq ct 32)`,ct) |> rhs o concl o BETA_CONV in
  let z=mk_comb(mk_comb(`mld_sign_z s1hat`,cp),y) in
  let hx=mk_comb(mk_comb(mk_comb(`mld_sign_hint_x 4 mld_poly_decompose_lo_88`,w),`s2hat:num->int32`),`t0hat:num->int32`) in
  let x=mk_comb(hx,cp) in
  let at=vsubst[y,`Y:num->int32`;w,`W:num->int32`;w1,`W1:num->byte`;hw1,`B:num->byte`;
                c,`c:num`;ct,`ct:num->byte`;cp,`cp:num->int32`;z,`z:num->num->int32`;x,`x:num->int32`] in
  let exec=MLDSA_SIGNING_EXEC "sign_attempt_44" (0xa238,0xa23c) in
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
  prove(`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !sp sig pc rb C tag dx db. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      PAIRWISE nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 4464),4464] /\
      ALLPAIRS nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 4464),4464] [word pc,libmldsa_size;ea,el] /\
      tag<=13 /\ rv32_mldsa44_sign_challenge pc sp mc mf rb ea el ev C ==>
   ?delta. !e n seed mu A s1hat s2hat t0hat. n<mld_max_signing_attempts 4 /\
     mld_sign_attempt_declass 4 4 32 39 mld_poly_uniform_gamma1_17 130994 95154 95232
       (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 mld_poly_decompose_lo_88 mld_polyvec_make_hint_88 80
       A s1hat s2hat t0hat mu seed (4*n)=(C,tag,dx,db) ==> ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          rv32_mldsa44_loop_head pc n e s /\ rv32_mldsa44_attempt_inputs sp sig A s1hat s2hat t0hat seed mu s /\
          read(memory :> bytes(ea,el)) s=ev)
     (\s. rv32_mldsa44_loop_test pc n (~(tag=13)) (APPEND delta e) s /\
          rv32_mldsa44_attempt_inputs sp sig A s1hat s2hat t0hat seed mu s /\
          (tag=13 ==> read(memory :> bytes(sig,2420)) s=num_of_bytelist(list_of_seq
            (mld_sign_attempt_sig 4 4 32 39 mld_poly_uniform_gamma1_17 mld_polyz_pack_17 576
              (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 mld_poly_decompose_lo_88 mld_polyvec_make_hint_88 80
              A s1hat s2hat t0hat mu seed (4*n)) 2420)) /\
          memaccess_inbounds delta [sig,2420;sp,0xac40;word_sub sp (word 4464),4464;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                                    word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                                   [sig,2420;word_add sp (word 0x7120),15136;word_sub sp (word 4464),4464])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S10;S11] ,,
      MAYCHANGE [memory :> bytes(sig,2420);memory :> bytes(word_add sp (word 0x7120),15136);memory :> bytes(word_sub sp (word 4464),4464)])`,
   REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ext") THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
   USE_THEN "ext" (fun h->select "commit" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL) h)
     [`sp:int32`;`pc:num`;`rb:int32`]) THEN
   select "challenge" MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CHALLENGE_CALL_TO_Z
     [`pc:num`;`sp:int32`;`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`;`C:num`] THEN
   USE_THEN "ext" (fun h->select "response" (MATCH_MP (SPEC_ALL(MATCH_MP
     (SPEC `tag:num` MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE) (ASSUME `tag<=13`))) h)
     [`pc:num`;`sp:int32`;`sig:int32`;`val(rb:int32)`;`dx:num->int32`;`db:num->byte`]) THEN
   USE_THEN "ext" (fun h->select "clear" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CLEAR_ATTEMPT) (CONJUNCT2 h))
      [`pc:num`;`sp:int32`]) THEN
   META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[mld_sign_attempt_declass;LET_DEF;LET_END_DEF;PAIR_EQ;ARITH] THEN STRIP_TAC THEN
   SUBGOAL_THEN(at `12<=tag ==> dx=(x:num->int32) /\ db=(B:num->byte)`) ASSUME_TAC THENL
    [DISCH_TAC THEN W(fun (asl,_)->let eq v=find (fun h->is_eq(concl h) && rhs(concl h)=v) (map snd asl) in
      let component v=SYM(REWRITE_RULE[eq `tag:num`;ASSUME `12<=tag`] (eq v)) in
      ACCEPT_TAC(CONJ (component `dx:num->int32`) (component `db:num->byte`)));ALL_TAC] THEN
   REWRITE_TAC[rv32_mldsa44_loop_head;rv32_mldsa44_loop_test;rv32_mldsa44_attempt_inputs;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   MLDSA_SPONGE_INIT_TAC ~imports [] THEN
   FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
   call "commit" 1 [`n:num`;`seed:num`;`mu:num`;`A:num->int32`] THEN
   call "challenge" 2 [ct] THEN
   SUBGOAL_THEN (at `!j. j<768 ==> read(memory :> bytes8(word_add (word_add sp (word 0x8920)) (word j))) s2=B j`)
     ASSUME_TAC THENL [ASM_SIMP_TAC[mld_sign_hint_w1;ARITH];ALL_TAC] THEN
   call "response" 3 [`C:num`;y;w;hw1;`s1hat:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;cp] THEN
   SUBGOAL_THEN (at `tag=13 ==> read(memory :> bytes(sig,2420)) s3=num_of_bytelist(list_of_seq
     (\t. if t<32 then ct t else if t<2336 then mld_polyvec_pack 576 mld_polyz_pack_17 (mld_polyvec z) (t-32)
          else mld_pack_hints 80 4 (mld_polyvec_make_hint_88 x B) (t-2336)) 2420)`) ASSUME_TAC THENL
    [DISCH_TAC THEN MATCH_MP_TAC MLDSA_SIGN44_RESPONSE_ENCODING THEN ASM_SIMP_TAC[ETA_AX];ALL_TAC] THEN
   REMOVE_THEN "clear" (MP_TAC o SPECL[`read events s3`;`word n:int32`;`if tag=13 then word 0:int32 else word 0xffffffff`]) THEN
   ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   DISCH_THEN(fun th->let args=snd(strip_comb(concl th)) in let s,body=dest_abs(el 2 args) in
     let keep=filter (fun q->not(is_comb(concl q) && name_of(fst(strip_comb(concl q)))="aligned_bytes_loaded")) (CONJUNCTS(ASSUME body)) in
     let out=end_itlist CONJ keep in let rule=ISPECL[el 1 args;el 3 args;el 2 args;mk_abs(s,concl out)] ENSURES_POSTCONDITION_THM in
     MP_TAC(MATCH_MP (BETA_RULE(INST[`riscv`,mk_var("step",type_of `riscv`)] rule)) (CONJ (GEN s (DISCH body out)) th))) THEN
   RISCV_BIGSTEP_TAC exec "s4" THEN
   RULE_ASSUM_TAC(REWRITE_RULE(map (fun k->WORD_RULE(vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(4464-k),`q:num`]
     `word_sub sp (word k):int32=word_add (word_sub sp (word 4464)) (word q)`)) [48;752])) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_attempt_sig;LET_DEF;LET_END_DEF;ARITH;COND_SWAP] THEN
   CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
