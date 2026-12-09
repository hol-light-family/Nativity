(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_secrets_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_ntt_rho_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_hash_pack_spec.ml";;

(* Start just after expanding the domain-separated seed. The trace can
   depend on public rho and the acceptance lists for the eleven short
   polynomials and the dummy lane at nonce 255. *)
let MLDSA65_KEYPAIR_ENCODE_KEYS  = assuming_proofs (fun () ->
  let stmt=`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk rho (D:num->bool list) pc sp.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates 6 5 rho /\
    PAIRWISE nonoverlapping [word_sub sp (word 37920),43328;pk,1952;sk,4032;word pc,libmldsa_size] /\
    ALLPAIRS nonoverlapping [word_sub sp (word 37920),43328;pk,1952;sk,4032] [ea,el] ==>
    ?delta. !e seed rb. mld_keypair_rho 6 5 seed=rho /\ mld_keypair_declass_65 seed=D /\ mld_keypair_terminates_65 seed ==>
    ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
          read PC s=word(pc+0xe298) /\ read SP s=sp /\ read S1 s=sk /\ read S2 s=pk /\
          read(memory :> bytes(word_add sp (word 5280),128)) s=num_of_bytelist(list_of_seq(mld_keypair_seedbuf 6 5 seed) 128) /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+0xe4b8) /\ read S11 s=word 5 /\
          read(memory :> bytes(pk,1952)) s=num_of_bytelist(list_of_seq(mld_keypair_pk_65 seed) 1952) /\
          read(memory :> bytes(sk,4032)) s=num_of_bytelist(list_of_seq(mld_keypair_sk_65 seed) 4032) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta
            [word_sub sp (word 37920),43328;pk,1952;sk,4032;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [word_sub sp (word 37920),43328;pk,1952;sk,4032])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 37920),43328);memory :> bytes(pk,1952);memory :> bytes(sk,4032)])` in
  let n=mk_small_numeral and pc=`pc:num` and pk=`pk:int32` and sk=`sk:int32` and seed=`seed:num` in
  let addr p k=if k=0 then p else vsubst[p,`p:int32`;n k,`k:num`] `word_add p (word k):int32` in
  let loc=addr `base:int32` in let top=loc 37920 and rptr=loc 43200 in
  let rho=`mld_keypair_rho 6 5 seed` and rp=`mld_keypair_rhoprime 6 5 seed` in
  let secret=`mld_keypair_s 4 6 5 seed` in let sh=mk_comb(`mld_polyvec_map mld_poly_ntt`,secret) in
  let packed=`\j. mld_polyvec_pack 128 mld_polyeta_pack_4 (mld_keypair_s 4 6 5 seed) (640+j)` in
  let key=`num_of_bytelist(list_of_seq (\j. mld_keypair_seedbuf 6 5 seed (96+j)) 32)` and pkey=`num_of_bytelist(list_of_seq(mld_keypair_pk_65 seed) 1952)` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let sub z=WORD_RULE(vsubst[n z,`z:num`;loc(37920-z),`q:int32`] `word_sub (word_add base (word 37920)) (word z):int32=q`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES;ETA_AX;LET_DEF;LET_END_DEF]@map sub [64;560;2784;37920] in
  let flat=DEPTH_CONV(fun t->if is_forall t && mem(rand(lhand(snd(dest_forall t)))) [`5`;`6`;`11`] then EXPAND_CASES_CONV t else failwith "not a lane") in
  let norm=REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o
    REWRITE_RULE(ar@[MAYCHANGE_REGS_PERMITTED_BY_ABI;C_ARGUMENTS]) o CONV_RULE flat in
  let model=norm(REWR_CONV mld_keypair_t `mld_keypair_t 4 6 5 mld_polyeta_pack_4 mld_polyeta_unpack_4 128 seed`) in
  let exec=MLDSA_SIGNING_EXEC "keypair_65_encode_keys" (0xe298,0xe4b8) in
  let trace lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let prep label th=MP_TAC(norm th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(trace label)] in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let big lab args j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(j-1)) THEN
    REMOVE_THEN lab (MP_TAC o norm o SPECL((list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st(j-1)])::args)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let derive th=MP_TAC(norm th) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC;STRIP_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    LABEL_TAC "sample" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_SAMPLE_AND_PACK_SECRETS) h) THEN
    LABEL_TAC "multiply" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_COMPUTE_PACK_T0_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    LABEL_TAC "ntt" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_NTT_RHO) (CONJUNCT1 h)) THEN
    LABEL_TAC "hash" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_HASH_PACK) h)) THEN
    MAP_EVERY X_GEN_TAC [pk;sk;`rho:num`;`D:num->bool list`;pc] THEN WORD_FORALL_OFFSET_TAC 37920 THEN X_GEN_TAC `base:int32` THEN
    REWRITE_TAC(ar@[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    USE_THEN "sample" (prep "secrets" o SPECL[sk;pc;top;`D:num->bool list`]) THEN
    USE_THEN "ntt" (prep "transformed" o SPECL[pc;top;pk;sk]) THEN
    USE_THEN "multiply" (prep "computed" o SPECL[addr pk 32;addr sk 1536;loc 37952;addr sk 768;rptr;`rho:num`;pc;top;`word(pc+0xe458):int32`]) THEN
    USE_THEN "hash" (prep "hashed" o SPECL[pk;sk;pc;top]) THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)) THEN
    MP_TAC(SPEC seed MLDSA65_KEYPAIR_ETA_TERMINATES) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS(norm th))) THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    MP_TAC(norm(REWRITE_RULE[GSYM mld_keypair_seedbuf] (SPECL[rptr;`6`;`5`;seed;st 0] MLDSA_RV32_KEYPAIR_SEEDBUF))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "expanded") STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN (vsubst[loc 43296,`p:int32`;key,`v:num`] `read(memory :> bytes(p,32)) s0=v`) ASSUME_TAC THENL
     [REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "expanded" (MP_TAC o SPEC `96+j`) THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN SIMP_TAC[];ALL_TAC] THEN
    big "secrets" [rp;`rb:int32`] 1 THEN derive (SPECL[top;sk;seed;st 1] MLDSA65_KEYPAIR_SECRET_LAYOUT) THEN
    big "transformed" [`val(mf:int32)`;`val(rb:int32)`;secret;rho] 2 THEN
    big "computed" [sh;packed;`rb:int32`] 3 THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM model]) THEN
    derive (SPECL[pk;seed;st 3] MLDSA65_KEYPAIR_ENCODED_PK) THEN
    big "hashed" [`rb:int32`;pkey;rho;key] 4 THEN derive (SPECL[sk;seed;st 4] MLDSA65_KEYPAIR_ENCODED_SK) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
