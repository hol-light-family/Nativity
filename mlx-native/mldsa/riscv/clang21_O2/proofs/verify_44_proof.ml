(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_VERIFY44_PURE_PREFIX = prove
 (MLDSA_VERIFY44_PURE_PREFIX_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ;BYTES8_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  REWRITE_TAC[mldsa_verify44_pure_prefix;num_of_bytelist] THEN
  REWRITE_TAC[READ_BYTES_COMBINE;ARITH_RULE `2=1+1`;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_ADD_0;VAL_WORD_0] THEN ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
  let exec = MLDSA_SIGNING_EXEC "verify_44" (layout_range "mldsa44_verify") in
  let regs = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] in
  let import = [`ea:int32`;`el:num`;`ev:num`] in
  let contracts = ASSUME `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let images i =
    let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
    SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b)
         (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
      ASSUME_TAC THENL
       [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let witness n th =
    X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let prefix_len = prove
   (`!ctx:byte list. LENGTH(mldsa_verify44_pure_prefix ctx)=2+LENGTH ctx`,
    REWRITE_TAC[mldsa_verify44_pure_prefix;LENGTH] THEN ARITH_TAC) in
  let pick n th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;prefix_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
       ((ASM_ARITH_TAC THEN NO_TAC) ORELSE (ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN(witness n)] in
  let bot_offset th =
    let tm = `word_sub (word_add bottom (word p)) (word q):int32 = word_add bottom (word d)` in
    let p,q = th in
    BITBLAST_RULE (vsubst [mk_small_numeral p,`p:num`;mk_small_numeral q,`q:num`;mk_small_numeral(p-q),`d:num`] tm) in
  let empty_bytes = prove
   (`!a s:riscvstate. read(memory :> bytes(a:int32,0)) s = 0`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL]) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC;WORD_ADD_0;
              ARITH_RULE `n+2=2+n`] in
  let setup_sp = prove
   (`!bottom:int32. aligned 16 bottom ==>
      word_and (word_add bottom (word 29872)) (word 4294967264) = word_add bottom (word 29856) \/
      word_and (word_add bottom (word 29872)) (word 4294967264) = word_add bottom (word 29872)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
      `word_and bottom (word 15):int32=word 0 ==>
       word_and (word_add bottom (word 29872)) (word 4294967264) = word_add bottom (word 29856) \/
       word_and (word_add bottom (word 29872)) (word 4294967264) = word_add bottom (word 29872)`) THEN
    UNDISCH_TAC `aligned 16 (bottom:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN MP_TAC(ISPECL [`bottom:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]) in
  let run off valid empty =
    let wsp = vsubst[mk_small_numeral off,`off:num`] `word_add bottom (word off):int32` in
    let const = [bot_offset(30256,30256);bot_offset(30256,384);bot_offset(off,29856);
      BITBLAST_RULE `word_add (word_add bottom (word 30256)) (word 4294966912):int32 =
                      word_add bottom (word 29872)`] in
    let frame_norm th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE(const @ norm) th) in
    let call_fill = MATCH_MP (SPECL (`mf:int32`::import) MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)
      (CONJUNCT2 contracts) in
    SUBGOAL_THEN (list_mk_comb(`aligned:num->int32->bool`,[`16`;wsp])) ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    witness "wipe" call_fill THEN
    (if valid then
       pick "core" (frame_norm(SPECL [`pc:num`;wsp;`word(pc+0xb780):int32`;`pk:int32`;`sig:int32`;
         `msg:int32`;wsp;`word 0:int32`;`key:num->byte`;`sg:num->byte`;
         `mldsa_verify44_pure_prefix context`;`m:byte list`;`0`;`mr:int32`]
         (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ import)
           MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT) contracts)))
     else ALL_TAC) THEN
    (if valid && not empty then
       witness "copy" (MATCH_MP (SPECL (`mc:int32`::import) MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL)
         (CONJUNCT1 contracts))
     else ALL_TAC) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
    let regs_norm = RULE_ASSUM_TAC(REWRITE_RULE(const @ norm)) in
    steps 1 1 THEN regs_norm THEN steps 2 12 THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `val(word(LENGTH(context:byte list)):int32)=LENGTH context` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT];ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_ule;relational2]) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if valid then
       steps 13 15 THEN
       SUBGOAL_THEN `(word(LENGTH(context:byte list)):int32=word 0 <=> LENGTH context=0)` ASSUME_TAC THENL
        [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
       MLDSA_SIGNING_BRANCH_TAC THEN
       (if empty then ALL_TAC
        else steps 16 25 THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 26 THEN
             images 26 THEN
             FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
             MLDSA_SIGNING_CALL_TAC ~simps:[ASSUME `val(word(LENGTH(context:byte list)):int32)=LENGTH context`] exec "copy"
               [`read events s`; `pc:num`;vsubst[mk_small_numeral(off+2),`off:num`] `word_add bottom (word off):int32`;
                `ctx:int32`;`word(LENGTH(context:byte list)):int32`;`num_of_bytelist(context:byte list)`;
                `word(pc+0xb758):int32`] 27 THEN
             steps 28 32) THEN
       let j = if empty then 16 else 33 in
       steps j (j+3) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_verify_internal):int32` (j+4) THEN
       images (j+4) THEN regs_norm THEN
       let st = mk_var("s" ^ string_of_int(j+4),`:riscvstate`) in
       SUBGOAL_THEN (vsubst[st,`s:riscvstate`;wsp,`a:int32`]
          `read(memory :> bytes(a,2+LENGTH context)) s = num_of_bytelist(mldsa_verify44_pure_prefix context)`)
           (fun th -> ASSUME_TAC(if empty then REWRITE_RULE
             [ASSUME `LENGTH(context:byte list)=0`;ADD_CLAUSES] th else th)) THENL
          [MATCH_MP_TAC MLDSA_VERIFY44_PURE_PREFIX THEN
           REWRITE_TAC norm THEN CONV_TAC NUM_REDUCE_CONV THEN
           ASM_REWRITE_TAC[WORD_ZX_0;empty_bytes] THEN
           (if empty then
              SUBGOAL_THEN `context:byte list=[]` ASSUME_TAC THENL
               [ASM_MESON_TAC[LENGTH_EQ_NIL];ASM_REWRITE_TAC[num_of_bytelist;WORD_ZX_0]]
            else ASM_REWRITE_TAC[] THEN
              ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH;
                           MOD_LT; ARITH_RULE `~(255<n) ==> n<256`]);
           ALL_TAC] THEN
       REMOVE_THEN "core" (MP_TAC o SPEC (list_mk_icomb "read" [`events`;st])) THEN
       ASM_REWRITE_TAC([prefix_len;ADD_CLAUSES;ARITH_RULE `n+2=2+n`;
         C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] @ norm) THEN
       RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+5)) THEN
       steps (j+6) (j+6)
     else steps 13 14) THEN
    let i = if not valid then 15 else (if empty then 23 else 40) in
    steps i (i+4) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` (i+5) THEN images(i+5) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "wipe"
      [`read events s`;`pc:num`;wsp;`word 0:int32`;`word 332:int32`;`word(pc+0xb79c):int32`] (i+6) THEN
    steps (i+7) (i+8) THEN regs_norm THEN steps (i+9) (i+17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC( [GSYM APPEND_ASSOC;APPEND] @ const @ norm) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 30256 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;bot_offset(30256,30256);WORD_ADD_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `bottom:int32` setup_sp) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   map (fun off -> ASM_CASES_TAC `255<LENGTH(context:byte list)` THENL
     [run off false false;
      ASM_CASES_TAC `LENGTH(context:byte list)=0` THENL [run off true true;run off true false]])
    [29856;29872]);;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY44_PURE_MU = prove
 (`!key ctxlen c mlen m mu.
      m < 2 EXP (8 * mlen)
      ==> mldsa_verify44_mu (word 0) key
            (mldsa_verify44_pure_prefix (bytelist_of_num ctxlen c))
            (bytelist_of_num mlen m) mu =
          mld_verify_mu 1312 key (2 + ctxlen)
            (num_of_bytelist(mld_domain_separation_prefix 0
                               (bytelist_of_num ctxlen c) []))
            mlen m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLDSA_VERIFY44_MU_VERIFY_MU; LENGTH_BYTELIST_OF_NUM;
               MLD_RV32_BYTELIST_OF_NUM_INV;
               MLDSA_VERIFY44_PURE_PREFIX_DOMAIN_SEPARATION] THEN
  REPEAT AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[mld_domain_separation_prefix; LENGTH; LENGTH_BYTELIST_OF_NUM] THEN
  ARITH_TAC);;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["msg",`m:int32`;
    "m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "context",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig m mlen ctx ctxlen pk sigb pkb M C (mf:int32) (mc:int32) pc
     base ra. D pc (word_add base (word 30256)) ra pk sig m ctx pkb sigb
     (bytelist_of_num mlen M) (bytelist_of_num ctxlen C) mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`]
   [MLD_FIPS204_MATRIX_TERMINATES_LIST;
    MLD_FIPS204_POLY_CHALLENGE_TERMINATES_LIST;
    ARITH]
   (MLD_RV32_POST_TAC ALL_TAC [mldsa_verify44_ok; MLD_RV32_VERIFY44_PURE_MU;
     LENGTH_BYTELIST_OF_NUM]));;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
