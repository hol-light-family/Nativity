(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
    let exec = MLDSA_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_EXEC in
    let addr n =
      if n = 0 then `bottom:int32` else
      vsubst[mk_small_numeral n,`n:num`] `word_add bottom (word n):int32` in
    let offset n d = WORD_RULE(vsubst
      [addr n,`a:int32`;mk_small_numeral d,`d:num`;addr(n-d),`b:int32`]
      `word_sub a (word d) = b:int32`) in
    let pc = `pc:num` and sp = addr 30320 and cl = `cl:byte list` in
    let ctxlen = `LENGTH(cl:byte list)` and digest = `mldsa_h m 64` in
    let status = `if 255 < LENGTH(cl:byte list) then word 0xfffffff7
      else if mldsa_verify44_ok sg key
        (mldsa_verify44_mu (word 0) key []
          (mld_domain_separation_prefix 12 cl (mldsa_h m 64)) 0)
      then word 0 else word 0xfffffffa:int32` in
    let imports = [`ea:int32`;`el:num`;`ev:num`] in
    let mc = `mc:int32` and mf = `mf:int32` and mr = `mr:int32` in
    let contracts = ASSUME
      `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
    let digest_call = MATCH_MP (SPECL (mf::imports)
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL) (CONJUNCT2 contracts) in
    let core_call = MATCH_MP (SPECL ([mc;mf] @ imports)
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL) contracts in
    let prefix = MATCH_MP (SPECL (mc::imports)
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_PREFIX) (CONJUNCT1 contracts) in
    let finish = MATCH_MP (SPECL (mf::imports)
      MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_RETURN) (CONJUNCT2 contracts) in
    let regs = [`S0`;`S1`;`S2`;`S3`;`S4`] in
    let saved = map (fun r -> mk_var(name_of r ^ "_init",`:int32`)) regs in
    let masked = `word_and (word_add bottom (word 29872)) (word 4294967264):int32` in
    let mask_aligned = prove
     (`!x:int32. aligned 32 x <=> word_and x (word 31) = word 0`,
      GEN_TAC THEN REWRITE_TAC[aligned;DIVIDES_MOD] THEN
      MP_TAC(ISPECL [`x:int32`;`5`]
        (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM VAL_EQ_0;VAL_WORD;DIMINDEX_32] THEN
      SIMP_TAC[MOD_LT;ARITH_RULE `x MOD 32 < 32`;
               ARITH_RULE `x < 32 ==> x < 2 EXP 32`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
    let mask_aligned = GEN_ALL (REWRITE_RULE[GSYM mask_aligned]
      (BITBLAST_RULE
        `word_and (word_and w (word 4294967264)) (word 31):int32 = word 0`)) in
    let run off =
      let buf = addr off in
      let rules = map (offset 30320) [30320;448;464;4;8;12;16;20;24] @
        [offset off 560;offset off 29856; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
         WORD_ADD_0; LET_DEF; LET_END_DEF] in
      let normalize th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE rules th) in
      let tidy = [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;
                  rv32_verify_shake256_44_spills] @ rules in
      let pick name th =
        MP_TAC(normalize th) THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC [ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
          REPEAT CONJ_TAC THEN
          ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
           (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
          DISCH_THEN(X_CHOOSE_THEN
            (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
      let at label tac g =
        try tac g with Failure msg -> failwith (label ^ ": " ^ msg) in
      let apply name args state = at name (
        REMOVE_THEN name (MP_TAC o SPECL args) THEN ASM_REWRITE_TAC tidy THEN
        RISCV_BIGSTEP_TAC exec state THEN ASM_REWRITE_TAC tidy THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]) in
      let restore state =
        SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
          `ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32))
                (val(mf:int32)) (val(mr:int32)))`) ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN NO_TAC; ALL_TAC] in
      let branch valid =
        (if valid then
           SUBGOAL_THEN
             `LENGTH(cl:byte list) <= 255 /\
              mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
              mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32))`
             STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LT]; ALL_TAC] THEN
           pick "verify" (SPECL
             [pc;sp;buf;`sig:int32`;`ctx:int32`;ctxlen;`pk:int32`;mr;
              `key:num->byte`;`sg:num->byte`;cl;digest] core_call)
         else pick "verify" (SPECL
           [pc;sp;buf;`sig:int32`;`ctx:int32`;ctxlen;`pk:int32`;mf;mr] prefix)) THEN
        EXISTS_TAC `APPEND (cleanup:(32 address_uarch_event)list)
                       (APPEND verify hash)` THEN
        GEN_TAC THEN ASM_REWRITE_TAC tidy THEN
        ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
        MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN
          `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
          ASSUME_TAC THENL
         [MATCH_MP_TAC (SPECL [`s0:riscvstate`;pc;`val(mc:int32)`;
            `val(mf:int32)`;`val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
          ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
        RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
        apply "hash" ([`e:(32 address_uarch_event)list`;`m:byte list`] @ saved) "s1" THEN
        at "restore after digest" (restore `s1:riscvstate`) THEN
        apply "verify"
          ([`read events (s1:riscvstate)`] @ (if valid then [] else [cl;digest]) @
           [`ra:int32`] @ saved) "s2" THEN
        (if valid then at "restore after verify" (restore `s2:riscvstate`) else ALL_TAC) THEN
        apply "cleanup" ([`read events (s2:riscvstate)`;status] @ saved) "s3" THEN
        at "final state" ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tidy THEN
        CONJ_TAC THENL
         [MLDSA_SIGNING_TRACE_TAC;
          REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
          DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC] in
      SUBGOAL_THEN (mk_comb(`aligned 32:int32->bool`,buf)) ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = masked then
          MATCH_ACCEPT_TAC (AP_TERM `aligned 32:int32->bool` th |>
            fun eq -> EQ_MP eq (SPEC (rand (rator masked)) mask_aligned))
        else failwith "SHAKE verifier local stack");
        ALL_TAC] THEN
      pick "hash" (SPECL
        [pc;sp;`ra:int32`;`sig:int32`;`msg:int32`;`LENGTH(m:byte list)`;
         `ctx:int32`;ctxlen;`pk:int32`;mc;mr] digest_call) THEN
      pick "cleanup" (SPECL [pc;sp;buf;`ra:int32`;mc;mr] finish) THEN
      ASM_CASES_TAC `255 < LENGTH(cl:byte list)` THENL [branch false;branch true] in
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC pc THEN
    WORD_FORALL_OFFSET_TAC 30320 THEN X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;offset 30320 30320] THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(mldsa_h m 64) = 64` ASSUME_TAC THENL
     [REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ]; ALL_TAC] THEN
    MP_TAC(SPEC (addr 29520) MLDSA_UNIFORM_LOCAL_SP) THEN ANTS_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [run 29872;run 29856]);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY44_SHAKE256_MU = prove
 (`!key ctxlen c mlen m.
      m < 2 EXP (8 * mlen)
      ==> mldsa_verify44_mu (word 0) key []
            (mld_domain_separation_prefix 12 (bytelist_of_num ctxlen c)
               (mldsa_h (bytelist_of_num mlen m) 64)) 0 =
          mld_verify_mu 1312 key 0 0 (ctxlen + 77)
            (num_of_bytelist(mld_domain_separation_prefix 12
               (bytelist_of_num ctxlen c)
               (bytelist_of_num 64 (num_of_bytelist
                  (list_of_seq (mld_shake256_byte mlen m) 64)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `list_of_seq (mld_shake256_byte mlen m) 64`
    BYTELIST_OF_NUM_OF_BYTELIST) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[mldsa_h; MLD_FIPS204_SHAKE256_BYTE] THEN
  REWRITE_TAC[MLDSA_VERIFY44_MU_VERIFY_MU; LENGTH; num_of_bytelist] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[mld_domain_separation_prefix; ARITH_EQ; LENGTH; LENGTH_APPEND;
              LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ; mld_prehash_oid] THEN
  ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "msg",`m:int32`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig m mlen ctx ctxlen pk sigb pkb M C (mf:int32) (mc:int32) pc
     base ra. D pc (word_add base (word 30320)) ra sig m ctx pk pkb sigb
     (bytelist_of_num mlen M) (bytelist_of_num ctxlen C) mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`]
   []
   (MLD_RV32_POST_TAC ALL_TAC [mldsa_verify44_ok;
     MLD_RV32_VERIFY44_SHAKE256_MU; LENGTH_BYTELIST_OF_NUM]));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
