(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_pk_from_sk_recompute k l p eta unpack depth entry stop decode copy compute =
  let n=mk_small_numeral and tmp=32+416*k in
  let sh=tmp+1024 and src=128+l*p and pklen=32+320*k and sklen=128+(k+l)*p+416*k in
  let key=sh+1024*l in let ro=key+160 in
  let at=vsubst[n k,`k:num`;n l,`l:num`;n p,`p:num`;n(eta+1),`bound:num`;unpack,`u:(num->byte)->num->int32`;
    n depth,`depth:num`;n(depth+ro+32),`extent:num`;n(ro+32),`toplen:num`;n ro,`ro:num`;n tmp,`tmp:num`;
    n sh,`sh:num`;n(1024*l),`shlen:num`;n(416*k),`tlen:num`;n pklen,`pklen:num`;n sklen,`sklen:num`;n entry,`entry:num`;n stop,`stop:num`] in
  let stmt=at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk rho pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     mld_matrix_terminates k l rho /\ nonoverlapping (word_sub sp (word depth),extent) (pk,pklen) /\
     ALLPAIRS nonoverlapping [word_sub sp (word depth),extent;pk,pklen] [sk,sklen;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e skb rb. mld_sk_rho skb=rho ==> ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=pk /\ read S2 s=sk /\
          read(memory :> bytes(word_add sp (word ro),32)) s=rho /\
          (!j. j<sklen ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+stop) /\ read S7 s=word_add sp (word 32) /\
          read S3 s=mld_polyvec_chknorm l (mld_sk_s1 u p skb) (word bound) /\
          read S4 s=mld_polyvec_chknorm k (mld_sk_s2 l u p skb) (word bound) /\
          read(memory :> bytes(pk,pklen)) s=num_of_bytelist(list_of_seq (mld_pk_from_sk_pk l u p skb) pklen) /\
          (!i. i<tlen ==> read(memory :> bytes8(word_add (word_add sp (word 32)) (word i))) s=
            mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo (mld_pk_from_sk_t l u p skb)) i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word depth),extent;pk,pklen;sk,sklen;
            word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [word_sub sp (word depth),depth;word_add sp (word 32),tlen;word_add sp (word tmp),1024;word_add sp (word sh),shlen;pk,pklen])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S7] ,, MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);
      memory :> bytes(word_add sp (word 32),tlen);memory :> bytes(word_add sp (word tmp),1024);memory :> bytes(word_add sp (word sh),shlen);memory :> bytes(pk,pklen)])` in
  let pc=`pc:num` and pk=`pk:int32` and sk=`sk:int32` and skb=`skb:num->byte` and rho=`rho:num` and base=`base:int32` in
  let addr a o'=if o'=0 then a else list_mk_icomb "word_add"[a;mk_comb(`word:num->int32`,n o')] in
  let loc=addr base in let top=loc depth and lo=loc(depth+32) and rp=loc(depth+ro) and hp=loc(depth+sh) in
  let ip=at `word(pc+stop):int32` and slice off=vsubst[n off,`off:num`] `\i. (skb:num->byte)(off+i)` in
  let x=slice 128 and y=slice src and f=at `mld_polyvec_map mld_poly_ntt (mld_sk_s1 u p skb)` in
  let t0=at `mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo (mld_pk_from_sk_t l u p skb))` in
  let sub offset=WORD_RULE(vsubst[top,`sp:int32`;n offset,`z:num`;loc(depth-offset),`b:int32`] `word_sub sp (word z):int32=b`) in
  let ar=[sub depth;sub 64;WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES;
    C_ARGUMENTS;C_RETURN;LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let norm=REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE ar in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let ant=ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let prep label th=MP_TAC(norm th) THEN ANTS_TAC THENL [ant;DISCH_THEN(witness label)] in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) and imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let ev j=list_mk_icomb "read"[`events:(riscvstate,(32 address_uarch_event)list)component`;st j] in
  let exec=MLDSA_SIGNING_EXEC ("pk_from_sk_recompute_"^string_of_int k) (entry,stop) in
  let big j lab args=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(j-1)) THEN
    REMOVE_THEN lab (MP_TAC o norm o SPECL(ev(j-1)::args)) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let view th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC;DISCH_TAC] in
  let s1=norm(REWR_CONV mld_sk_s1 (at `mld_sk_s1 u p skb`)) and s2=norm(REWR_CONV mld_sk_s2 (at `mld_sk_s2 l u p skb`)) in
  let calc=norm(REWR_CONV mld_pk_from_sk_t (at `mld_pk_from_sk_t l u p skb`)) in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h->LABEL_TAC "mul" (MATCH_MP(SPEC_ALL compute) h) THEN
    LABEL_TAC "cpy" (MATCH_MP(SPEC_ALL copy) (CONJUNCT1 h))) THEN MAP_EVERY X_GEN_TAC[pk;sk;rho;pc] THEN
    WORD_FORALL_OFFSET_TAC depth THEN X_GEN_TAC base THEN REWRITE_TAC(ar@[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    prep "dec" (SPECL[pc;top;sk] decode) THEN USE_THEN "cpy" (prep "copied" o SPECL[top;pk;pc]) THEN
    USE_THEN "mul" (prep "packed" o SPECL[addr pk 32;lo;hp;addr sk src;rp;rho;pc;top;ip]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    FIRST_ASSUM(fun th->let rule=MATCH_MP(SPECL[sk;n sklen;skb;st 0] MLDSA_PK_FROM_SK_SLICE) th in
      MAP_EVERY (fun(off,len)->ASSUME_TAC(MP(SPECL[n off;n len] rule)(ARITH_RULE(mk_binop (`(<=):num->num->bool`) (mk_binop `(+):num->num->num` (n off) (n len)) (n sklen))))) [128,l*p;src,k*p]) THEN
    big 1 "dec" ([x;y]@imports) THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM s1;GSYM s2]) THEN
    big 2 "copied" [addr sk src;at `mld_sk_rho skb`;el 1 imports;el 2 imports] THEN
    FIRST_ASSUM(fun th->let rule=MATCH_MP(SPECL[sk;n sklen;skb;st 2] MLDSA_PK_FROM_SK_S2_ROWS) th in
      MP_TAC(norm(SPECL[n src;n p;n k] rule))) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    big 3 "packed" [f;y;`rb:int32`] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM calc]) THEN
    view(SPECL[pk;st 3;n k;n l;unpack;n p;skb] MLDSA_PK_FROM_SK_ENCODED_PK) THEN
    view(SPECL[base;n(depth+32);n 416;t0;n k;st 3] MLDSA_RV32_KEYPAIR_JOIN8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
