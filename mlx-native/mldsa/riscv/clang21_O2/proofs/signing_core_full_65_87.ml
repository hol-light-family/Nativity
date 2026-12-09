(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_events_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_events_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_lists_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_frame_65_87_spec.ml";;

(* The per-attempt response and SampleInBall obligations are explicit.
   The resulting depth includes 5072 bytes for the matrix callee and
   16 bytes for the alignment of the working stack. *)
let mldsa_sign_wide_core entry localoff sample ret polyoff coff tau clen sigbytes core list_result
    ok_def sig_def declass_ok enter exit reached trace iteration_contract =
  let n=mk_small_numeral and depth=localoff+2032+5088 in
  let op=fst(strip_comb(lhs(concl(SPEC_ALL core)))) in
  let at=vsubst[op,mk_var("core",type_of op);n depth,`depth:num`;n sample,`sample:num`;n ret,`ret:num`;
    n polyoff,`polyoff:num`;n coff,`coff:num`;n tau,`tau:num`;n clen,`clen:num`] in
  let target=at `!mc mf rb ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev /\
      rv32_mldsa_wide_image_challenges sample ret polyoff coff tau clen mc mf rb ea el ev ==>
      (core:num->int32->int32->int32->int32->num->num->bool) depth mf mc rb ea el ev` in
  prove(mk_imp(lhand(concl iteration_contract),target),DISCH_THEN(fun response->
  let iterations=MP iteration_contract response in
  let exec=MLDSA_SIGNING_EXEC ("sign_complete_"^string_of_int sigbytes) (entry,entry+4) in
  let addr i=vsubst[n i,`k:num`] `word_add base (word k):int32` in
  let extargs=[`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let inputargs=[`sig:int32`;`m:int32`;`mlen:num`;`pre:int32`;`prelen:num`;`coins:int32`;`sk:int32`;`ext:int32`] in
  let lists=[`skl:byte list`;`ml:byte list`;`prel:byte list`;`rndl:byte list`] in
  let skb=`\j. EL j (skl:byte list)` and mu=`num_of_bytelist(rv32_mldsa_mu ext skl ml prel)` and rnd=`num_of_bytelist(rndl:byte list)` in
  let rho=mk_comb(`mld_sk_rho`,skb) and ok=list_mk_comb(lhs(concl ok_def),[skb;mu;rnd]) in
  let regs=[`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] in
  let names=map(fun c->mk_var("saved"^name_of c,`:int32`)) regs in
  let saved=mk_abs(`j:num`,list_mk_icomb "EL" [`j:num`;mk_list(names,`:int32`)]) in
  let elnums=map(fun j->EL_CONV(list_mk_icomb "EL" [n j;mk_list(names,`:int32`)])) (0--11) in
  let restore=addr (depth-2032) in
  let add a b=WORD_RULE(vsubst[n a,`a:num`;n b,`b:num`;n(a+b),`kadded:num`]
    `word_add (word_add base (word a)) (word b):int32=word_add base (word kadded)`)
  and sub a b=WORD_RULE(vsubst[n a,`a:num`;n b,`b:num`;n(a-b),`dif:num`]
    `word_sub (word_add base (word a)) (word b):int32=word_add base (word dif)`) in
  let fixed=[add (depth-2032) 2032;sub depth 2032;sub (depth-2032) localoff;sub depth depth;WORD_ADD_0] in
  let layout fixes=ASM_REWRITE_TAC(fixes@[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES]) THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let body q=let work=addr q in let fixes=fixed@[sub q 5072;sub q 4480] in
    USE_THEN "ext" (fun h->MP_TAC(SPECL ([`pc:num`;restore;work]@inputargs@[`rb:int32`;rho])
      (MATCH_MP (SPECL extargs enter) h))) THEN ANTS_TAC THENL [layout fixes;DISCH_THEN(LABEL_TAC "enter")] THEN
    USE_THEN "ext" (fun h->MP_TAC(SPECL ([work;`sig:int32`;`pc:num`;`rb:int32`;skb;mu;rnd])
       (MATCH_MP (SPECL extargs iterations) h))) THEN
    DISCH_THEN(LABEL_TAC "iterations") THEN
    USE_THEN "ext" (fun h->MP_TAC(SPECL [`pc:num`;work;restore;`ra:int32`;`sig:int32`;mk_neg ok]
       (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] exit) (CONJUNCT2 h)))) THEN
    ANTS_TAC THENL [layout fixes;DISCH_THEN(LABEL_TAC "finish")] THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun reg->ENSURES_PRESERVED_TAC ("saved"^name_of reg) reg) regs THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL ([`s0:riscvstate`;`pc:num`]@imports) MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    REMOVE_THEN "enter" (MP_TAC o SPECL ([`e:(32 address_uarch_event)list`]@lists@[saved;`ra:int32`])) THEN
    ASM_REWRITE_TAC(fixed@elnums@[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    REMOVE_THEN "iterations" (MP_TAC o SPEC `read events s1`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST [layout fixes THEN NO_TAC;
       MATCH_MP_TAC (SPECL [`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`;`pc:num`;work;skb;mu;rnd] reached) THEN layout fixes];ALL_TAC] THEN
    ASM_REWRITE_TAC[rv32_mldsa_wide_iteration_data;rv32_mldsa_wide_attempt_inputs;rv32_mldsa_wide_loop_head;rv32_mldsa_wide_loop_local;LET_DEF;LET_END_DEF;ARITH;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rv32_mldsa_wide_loop_exit;ARITH] o check (fun h->name_of(fst(strip_comb(concl h)))="rv32_mldsa_wide_loop_exit")) THEN
    (let finish candidate=REMOVE_THEN "finish" (MP_TAC o SPECL[candidate;`read events s2`;saved]) in
     ASM_CASES_TAC ok THENL [FIRST_ASSUM(ASSUME_TAC o C MP (ASSUME ok)) THEN
       finish (list_mk_icomb "num_of_bytelist" [list_mk_icomb "list_of_seq" [list_mk_comb(lhs(concl sig_def),[skb;mu;rnd]);n sigbytes]]);
       finish (vsubst[n sigbytes,`len:num`] `read(memory :> bytes(sig,len)) s2`)]) THEN
    ASM_REWRITE_TAC(fixed@elnums@[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ARITH]) THEN
    RISCV_BIGSTEP_TAC exec "s3" THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(fixed@elnums@[trace;LET_DEF;LET_END_DEF;
       declass_ok;MLD_OK;MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED;GSYM APPEND_ASSOC]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MESON[] `(?d. P d /\ d=x /\ Q d) <=> P x /\ Q x`;GSYM APPEND_ASSOC;MEMACCESS_INBOUNDS_APPEND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE fixes) THEN ASM_REWRITE_TAC(fixes@[PAIR_EQ]) THEN REPEAT CONJ_TAC THEN FIRST [MONOTONE_MAYCHANGE_TAC THEN NO_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun th->LABEL_TAC "ext" (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN REWRITE_TAC[core] THEN
  EXISTS_TAC (list_mk_comb(fst(strip_comb(lhs(concl(SPEC_ALL trace)))),[`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`])) THEN
  MAP_EVERY X_GEN_TAC ([`e:(32 address_uarch_event)list`]@inputargs@lists@[`pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  REWRITE_TAC(fixed@[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  SUBGOAL_THEN(vsubst[rho,`r:num`] `r<2 EXP 256`) ASSUME_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[mld_sk_rho] THEN MATCH_ACCEPT_TAC(REWRITE_RULE[ARITH_RULE `8*32=256`]
      (SPECL[skb;`32`] MLD_FIPS204_BYTELIST_NUM_BOUND));ALL_TAC] THEN
  MP_TAC(SPECL [`ext:int32`;`skl:byte list`;`ml:byte list`;`prel:byte list`;`rndl:byte list`] list_result) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  DISJ_CASES_THEN ASSUME_TAC (MATCH_MP (SPEC `base:int32` MLDSA_SIGN44_STACK_CASES) (ASSUME `aligned 16 (base:int32)`)) THENL
   [body 5088;body 5072]));;
