(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_keys_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_enter_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_seed_expand_spec.ml";;

let MLDSA65_KEYPAIR_LOCAL_SP_STMT =
 `!base:int32. aligned 16 base ==>
   word_and (word_add base (word 37936)) (word 4294967264)=word_add base (word 37936) \/
   word_and (word_add base (word 37936)) (word 4294967264)=word_add base (word 37920)`;;

let MLDSA65_KEYPAIR_LOCAL_SP = assume_spec MLDSA65_KEYPAIR_LOCAL_SP_STMT;;

let MLDSA65_KEYPAIR_INTERNAL_RUN  = assuming_proofs (fun () ->
  let stmt=`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk buf rho (D:num->bool list) pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
     mld_matrix_terminates 6 5 rho /\
     PAIRWISE nonoverlapping [pk,1952;sk,4032;buf,32;word_sub stackpointer (word 43408),43408] /\
     ALLPAIRS nonoverlapping [pk,1952;sk,4032;word_sub stackpointer (word 43408),43408] [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e seed rb. seed<2 EXP 256 /\ mld_keypair_terminates_65 seed /\ mld_keypair_rho 6 5 seed=rho /\ mld_keypair_declass_65 seed=D ==>
     ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
           read PC s=word(pc + mldsa65_keypair_internal) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [pk;sk;buf] s /\
           read(memory :> bytes(ea,el)) s=ev /\ read(memory :> bytes(buf,32)) s=seed /\ read events s=e)
      (\s. read PC s=ra /\ C_RETURN s=word 0 /\
           read(memory :> bytes(pk,1952)) s=num_of_bytelist(list_of_seq(mld_keypair_pk_65 seed) 1952) /\
           read(memory :> bytes(sk,4032)) s=num_of_bytelist(list_of_seq(mld_keypair_sk_65 seed) 4032) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta
            [pk,1952;sk,4032;buf,32;word_sub stackpointer (word 43408),43408;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;
             word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
            [pk,1952;sk,4032;word_sub stackpointer (word 43408),43408])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(pk,1952);memory :> bytes(sk,4032);
      memory :> bytes(word_sub stackpointer (word 43408),43408)])` in
  let n=mk_small_numeral and pc=`pc:num` and pk=`pk:int32` and sk=`sk:int32` and buf=`buf:int32` and ra=`ra:int32` in
  let loc k=if k=0 then `base:int32` else vsubst[n k,`k:num`] `word_add base (word k):int32` in
  let sub k z=WORD_RULE(vsubst[loc k,`p:int32`;n z,`n:num`;loc(k-z),`q:int32`] `word_sub p (word n):int32=q`) in
  let restore=loc 41376 and ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES;
     C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;sub 43408 43408;sub 41376 3440] in
  let norm k=REWRITE_RULE[ADD_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o
              REWRITE_RULE(ar@[sub k 37920;sub k 528]) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] and st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let reg j=mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`) in
  let saved=mk_abs(`j:num`,itlist(fun j rest->mk_cond(mk_eq(`j:num`,n j),mk_var("S"^string_of_int j^"_init",`:int32`),rest))
    (0--10) `S11_init:int32`) in
  let exec=MLDSA_SIGNING_EXEC "keypair_internal_run_65" (layout_range "mldsa65_keypair_internal") in
  let trace lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let ant=ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
          ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let prep k lab th=MP_TAC(norm k th) THEN ANTS_TAC THENL [ant;DISCH_THEN(trace lab)] in
  let event j=list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st j] in
  let run j=RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let restore_image j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st j) in
  let bytes=prove(`!s:riscvstate p. val(read(memory :> bytes256 p) s)=read(memory :> bytes(p,32)) s`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;BYTES256_WBYTES;VAL_READ_WBYTES;DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV) in
  let apply k=USE_THEN "encode" (prep k "keys" o SPECL[pk;sk;`rho:num`;`D:num->bool list`;pc;loc k]) THEN
    USE_THEN "finish" (prep k "wiped" o SPECL[pc;loc k;restore;ra]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `seed<2 EXP 256` ASSUME_TAC THENL [CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MLDSA_SPONGE_INIT_TAC ~imports (map reg (0--11)) THEN
    SUBGOAL_THEN `read(memory :> bytes256 buf) s0=word seed` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;bytes;VAL_WORD;DIMINDEX_256] THEN ASM_SIMP_TAC[MOD_LT];ALL_TAC] THEN
    MP_TAC(norm k (SPECL[`e:(32 address_uarch_event)list`;pc;restore;loc k;pk;sk;buf;ra;saved] MLDSA65_KEYPAIR_ENTER)) THEN ANTS_TAC THENL [ant;run 1] THEN
    restore_image 1 THEN USE_THEN "expand" (MP_TAC o norm k o SPECL[event 1;loc k;buf;`word seed:int256`;pc;hd imports;last imports]) THEN
    ANTS_TAC THENL [ant;ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD;DIMINDEX_256;MOD_LT] THEN run 2 THEN restore_image 2 THEN
    REMOVE_THEN "keys" (MP_TAC o norm k o SPECL[event 2;`seed:num`;`rb:int32`]) THEN ASM_REWRITE_TAC[] THEN run 3 THEN
    restore_image 3 THEN FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    REMOVE_THEN "wiped" (MP_TAC o norm k o SPECL[event 3;saved]) THEN ASM_REWRITE_TAC[] THEN run 4 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    LABEL_TAC "encode" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_ENCODE_KEYS) h) THEN
    trace "expand" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_INTERNAL_SEED_EXPANSION) (CONJUNCT2 h)) THEN
    LABEL_TAC "finish" (MATCH_MP(SPEC_ALL MLDSA65_KEYPAIR_CLEAR_AND_RETURN) (CONJUNCT2 h))) THEN
    MAP_EVERY X_GEN_TAC [pk;sk;buf;`rho:num`;`D:num->bool list`;pc] THEN WORD_FORALL_OFFSET_TAC 43408 THEN MAP_EVERY X_GEN_TAC [`base:int32`;ra] THEN
    REWRITE_TAC(ar@[ALLPAIRS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES]) THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC(MATCH_MP(SPEC `base:int32` MLDSA65_KEYPAIR_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`)) THENL
     [apply 37936;apply 37920]));;
