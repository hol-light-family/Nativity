(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

(* The incoming SP is 16-byte aligned. Clang aligns its local frame down
   to 32 bytes and calls compute_pack_t0_t1 from that SP. Both possible
   alignments fit in depth. Fix the event witness before introducing skb,
   using only rho and the final validity bit from the secret key. *)
let mldsa_pk_from_sk_run k l p eta unpack lower scratch entry finish enter header recalc cmp hash result clear =
  let n=mk_small_numeral and pklen=32+320*k and sklen=128+(k+l)*p+416*k in
  let depth=scratch+lower+2032+16 and tr=32+416*k+1024+1024*l+96 in
  let at=vsubst[n depth,`depth:num`;n entry,`entry:num`;n k,`k:num`;n l,`l:num`;n p,`p:num`;n eta,`eta:num`;
    n pklen,`pklen:num`;n sklen,`sklen:num`;unpack,`u:(num->byte)->num->int32`] in
  let stmt=at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk rho ok pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
     mld_matrix_terminates k l rho /\ nonoverlapping (pk,pklen) (word_sub stackpointer (word depth),depth) /\
     ALLPAIRS nonoverlapping [pk,pklen;word_sub stackpointer (word depth),depth] [sk,sklen;word pc,libmldsa_size;ea,el] ==>
     ?delta. !e skb rb. mld_sk_rho skb=rho /\ (mld_pk_from_sk_valid k l eta u p skb <=> ok) ==>
     ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
           read PC s=word(pc+entry) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [pk;sk] s /\
           read(memory :> bytes(ea,el)) s=ev /\ (!j. j<sklen ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) /\ read events s=e)
      (\s. read PC s=ra /\ C_RETURN s=(if ok then word 0 else word 0xfffffff9) /\
           read(memory :> bytes(pk,pklen)) s=(if ok then num_of_bytelist(list_of_seq(mld_pk_from_sk_pk l u p skb) pklen) else 0) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta [sk,sklen;pk,pklen;word_sub stackpointer (word depth),depth;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
             [pk,pklen;word_sub stackpointer (word depth),depth])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(pk,pklen);memory :> bytes(word_sub stackpointer (word depth),depth)])` in
  let pc=`pc:num` and pk=`pk:int32` and sk=`sk:int32` and ra=`ra:int32` and skb=`skb:num->byte` and rho=`rho:num` and ok=`ok:bool` in
  let base=`base:int32` and addr a o'=if o'=0 then a else list_mk_icomb "word_add"[a;mk_comb(`word:num->int32`,n o')] in
  let loc=addr base in let restore=loc(depth-2032) in
  let sub k z=WORD_RULE(vsubst[loc k,`p:int32`;n z,`z:num`;loc(k-z),`q:int32`] `word_sub p (word z):int32=q`) in
  let ar=[sub depth depth;sub(depth-2032)lower;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_ASSOC;ADD_CLAUSES;
    C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let norm w=REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[sub w 560;sub w scratch]) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] and st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let read r j=list_mk_icomb "read"[r;st j] and reg j=mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`) in
  let events=read `events:(riscvstate,(32 address_uarch_event)list)component` in
  let saved=mk_abs(`j:num`,itlist(fun j rest->mk_cond(mk_eq(`j:num`,n j),mk_var("S"^string_of_int j^"_init",`:int32`),rest))
    (0--6) `S7_init:int32`) in
  let rr=`mld_sk_rho skb` and oldtr=`\i. (skb:num->byte)(64+i)` and t0off=128+(k+l)*p in
  let trval=`num_of_bytelist(list_of_seq (\i. (skb:num->byte)(64+i)) 64)` and pval=at `num_of_bytelist(list_of_seq(mld_pk_from_sk_pk l u p skb) pklen)` in
  let t0=at `mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo (mld_pk_from_sk_t l u p skb))` and
    t0sk=vsubst[n t0off,`off:num`] `\i. (skb:num->byte)(off+i)` in
  let b1=at `mld_polyvec_chknorm l (mld_sk_s1 u p skb) (word(eta+1))` and b2=at `mld_polyvec_chknorm k (mld_sk_s2 l u p skb) (word(eta+1))` in
  let exec=MLDSA_SIGNING_EXEC ("pk_from_sk_run_"^string_of_int k) (entry,finish) in
  let ant=ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let prep w lab th=MP_TAC(norm w th) THEN ANTS_TAC THENL [ant;DISCH_THEN(witness lab)] in
  let image j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st j) in
  let got=FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) in
  let run j=RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let push w lab args=REMOVE_THEN lab (MP_TAC o norm w o SPECL args) in
  let bound=prove(`!skb:num->byte. mld_sk_rho skb<2 EXP 256`,GEN_TAC THEN REWRITE_TAC[mld_sk_rho] THEN
    MP_TAC(ISPEC `list_of_seq (skb:num->byte) 32` NUM_OF_BYTELIST_BOUND) THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN CONV_TAC NUM_REDUCE_CONV) in
  let apply w=
    USE_THEN "hdr" (prep w "header" o SPECL[loc w;sk;pc]) THEN
    USE_THEN "rec" (prep w "calced" o SPECL[pk;sk;rho;pc;loc w]) THEN
    USE_THEN "sha" (prep w "checked" o SPECL[pc;loc w;pk;ok]) THEN
    USE_THEN "sel" (prep w "selected" o SPECL[pc;pk;ok]) THEN
    USE_THEN "wipe" (prep w "wiped" o SPECL[pc;loc w;restore;ra]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "valid")) THEN
    MLDSA_SPONGE_INIT_TAC ~imports (map reg (0--7)) THEN
    MP_TAC(norm w(SPECL[`e:(32 address_uarch_event)list`;pc;restore;loc w;pk;sk;ra;saved] enter)) THEN ANTS_TAC THENL [ant;run 1] THEN
    image 1 THEN MP_TAC(norm w(SPECL[sk;n sklen;skb;st 1] MLDSA_PK_FROM_SK_HEADER_BYTES)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    push w "header" [events 1;mk_comb(`word:num->int256`,rr);trval;el 1 imports;el 2 imports] THEN ASM_REWRITE_TAC[] THEN run 2 THEN
    SUBGOAL_THEN (vsubst[loc(w+tr+64),`a:int32`] `read(memory :> bytes(a,32)) s2=mld_sk_rho skb`) ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM MLDSA_PK_FROM_SK_VAL256] THEN ASM_REWRITE_TAC[VAL_WORD;DIMINDEX_256] THEN SIMP_TAC[MOD_LT;bound];ALL_TAC] THEN
    image 2 THEN push w "calced" [events 2;skb;`rb:int32`] THEN ASM_REWRITE_TAC[] THEN run 3 THEN
    FIRST_ASSUM(fun th->MP_TAC(norm w(SPECL[n t0off;n(416*k)](MATCH_MP(SPECL[sk;n sklen;skb;st 3] MLDSA_PK_FROM_SK_SLICE) th)))) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(norm w(SPECL[events 3;pc;sk;loc(w+32);t0;t0sk] cmp)) THEN ASM_REWRITE_TAC[] THEN run 4 THEN
    FIRST_ASSUM(ASSUME_TAC o norm w o REWRITE_RULE[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] o check(fun h->is_eq(concl h) && rhs(concl h)=trval)) THEN
    image 4 THEN push w "checked" [events 4;read `S2` 4;read `S5` 4;b1;b2;oldtr;pval;hd imports;el 2 imports] THEN ANTS_TAC THENL
     [USE_THEN "valid" (MP_TAC o norm w o REWRITE_RULE[mld_pk_from_sk_valid;MLDSA_PK_FROM_SK_DIFF_MASK]) THEN
      ASM_REWRITE_TAC[MLDSA_PK_FROM_SK_DIFF_MASK] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC WORD_REDUCE_CONV THEN MESON_TAC[];
      ALL_TAC] THEN ASM_REWRITE_TAC[] THEN run 5 THEN image 5 THEN got THEN
    push w "selected" [events 5;pval;loc w] THEN ANTS_TAC THENL [ant;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN run 6 THEN
    image 6 THEN got THEN push w "wiped" [events 6;`if ok then word 0 else word 0xfffffff9:int32`;saved] THEN ASM_REWRITE_TAC[] THEN run 7 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let al=prove(mk_imp(`aligned 16 (base:int32)`,mk_disj(mk_eq(list_mk_icomb "word_and"[loc(scratch+16);`word 4294967264:int32`],loc(scratch+16)),
    mk_eq(list_mk_icomb "word_and"[loc(scratch+16);`word 4294967264:int32`],loc scratch))),
    DISCH_TAC THEN MP_TAC(SPEC(loc(scratch+16-352)) MLDSA_UNIFORM_LOCAL_SP) THEN ANTS_TAC THENL
    [ALIGNED_WORD_EXTENDED_TAC;REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV]) in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h->MAP_EVERY (fun(lab,callee,ext)->LABEL_TAC lab (MATCH_MP(SPEC_ALL callee) ext))
     ["hdr",header,CONJUNCT1 h;"rec",recalc,h;"sha",hash,CONJUNCT2 h;"sel",result,CONJUNCT2 h;"wipe",clear,CONJUNCT2 h]) THEN
    MAP_EVERY X_GEN_TAC[pk;sk;rho;ok;pc] THEN WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC[base;ra] THEN
    REWRITE_TAC(ar@[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC(MATCH_MP al (ASSUME `aligned 16 (base:int32)`)) THENL [apply(scratch+16);apply scratch]);;
