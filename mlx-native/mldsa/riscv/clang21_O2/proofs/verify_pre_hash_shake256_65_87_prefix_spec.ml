(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_layout.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_tables_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let verify_shake256_prefix cfg =
  let term = verify_shake256_term cfg in
  let exec = MLDSA_SIGNING_EXEC ("verify_pre_hash_shake256_" ^ string_of_int cfg.level ^ "_prefix") (cfg.entry+0x4c,cfg.entry+0xd8) in
  let oid_loaded = List.nth (mldsa_prefix_oid_bytes cfg.oid_records) 11 in
  prove
 ((term `!mc ea el ev. memcpy_full_contract mc ea el ev
    ==> !pc sp buf sig ctx ctxlen pk (mf:int32) (mr:int32).
      aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
      aligned 16 buf /\ aligned 4 mc /\ ctxlen < 2 EXP 32 /\
      ALLPAIRS nonoverlapping [word_add buf (word 64),332]
        [buf,64; word_sub sp (word 24),24; ctx,ctxlen;
         sig,vh_sigbytes; pk,vh_pkbytes; word pc,libmldsa_size; ea,el]
      ==> ?delta. !e cl digest ra r0 r1 r2 r3 r4.
        LENGTH cl = ctxlen /\ LENGTH digest = 64
        ==> ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+vh_digest_return) /\ read SP s = buf /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_wide_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read SP s = buf /\ read S0 s = sp /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_wide_spills s sp ra r0 r1 r2 r3 r4 /\
               (if 255 < ctxlen then
                  read PC s = word(pc+vh_cleanup) /\ read S1 s = word 0xfffffff7
                else
                  read PC s = word(pc+vh_core_entry) /\ read RA s = word(pc+vh_core_return) /\
                  C_ARGUMENTS [sig;word_add buf (word 64);word(77+ctxlen);
                               word 0;word 0;pk;word 0] s /\
                  read (memory :> bytes(word_add buf (word 64),77+ctxlen)) s =
                    num_of_bytelist(mld_domain_separation_prefix 12 cl digest)) /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [word_add buf (word 64),332; ctx,ctxlen; buf,64;
                  word(pc+vh_oid),11; word(pc + got_memcpy),4; ea,el]
                 [word_add buf (word 64),332])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4] ,,
           MAYCHANGE [memory :> bytes(word_add buf (word 64),332)])`),
  let copy x = MLDSA_SIGNING_CALL_TAC exec "copy"
    [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;x;`read RA s`] in
  let plt = RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` in
  let finish label =
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS label THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[WORD_RULE `word(77+n):int32 = word_add (word n) (word 77)`] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  let init empty =
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; rv32_verify_shake256_wide_spills] THEN
    ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP th))
      [MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY; oid_loaded] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
                            `val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if empty then ALL_TAC else
      SUBGOAL_THEN `val(word ctxlen:int32) = ctxlen` ASSUME_TAC THENL
       [ASM_SIMP_TAC[VAL_WORD;DIMINDEX_32;MOD_LT];ALL_TAC] THEN
      SUBGOAL_THEN `ctxlen MOD 4294967296 = ctxlen` ASSUME_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC]) THEN
    RV32_IMAGE_STEPS_TAC exec [23;24] in
  let valid empty =
      init empty THEN MLDSA_SIGNING_BRANCH_TAC THEN
      (if empty then ALL_TAC else
        SUBGOAL_THEN `ctxlen <= 255 /\ 77+ctxlen <= 332` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC;ALL_TAC]) THEN
      (if empty then ALL_TAC else
        SUBGOAL_THEN `~(word ctxlen:int32 = word 0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[VAL_WORD_0];ALL_TAC]) THEN
      RV32_IMAGE_STEPS_TAC exec (30--33) THEN MLDSA_SIGNING_BRANCH_TAC THEN
      (if empty then ALL_TAC else
        RV32_IMAGE_STEPS_TAC exec (34--37) THEN plt 38 THEN copy `num_of_bytelist cl` 39) THEN
      RV32_IMAGE_STEPS_TAC exec (40--46) THEN plt 47 THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `read A1 s47` then
        let eq = prove(mk_eq(rhs(concl th),(term `word(pc+vh_oid):int32`)),
                       REWRITE_TAC[WORD_ADD] THEN BITBLAST_TAC) in
        RULE_ASSUM_TAC(REWRITE_RULE[eq]) else failwith "SHAKE256 OID pointer") THEN
      copy `num_of_bytelist(mld_prehash_oid 12)` 48 THEN
      RV32_IMAGE_STEPS_TAC exec (49--52) THEN plt 53 THEN copy `num_of_bytelist digest` 54 THEN
      RV32_IMAGE_STEPS_TAC exec (55--62) THEN
      RV32_JALR_STEP_TAC exec (term `word(pc+vh_core_entry):int32`) 63 THEN
      (if empty then SUBGOAL_THEN `cl:byte list = []` ASSUME_TAC THENL
        [ASM_MESON_TAC[LENGTH_EQ_NIL];ALL_TAC] else ALL_TAC) THEN
      let l = if empty then `0` else `ctxlen:num` in
      SUBGOAL_THEN (vsubst[l,`l:num`]
        `read (memory :> bytes(word_add buf (word 64),77+l)) s63 =
         num_of_bytelist(mld_domain_separation_prefix 12 cl digest)`)
        (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES]) THENL
       [MP_TAC(SPECL [`s63:riscvstate`;`word_add buf (word 64):int32`;`12`;
                      `cl:byte list`;`digest:byte list`;l;`64`] MLDSA_SIGNING_PREFIX_HASH) THEN
        REWRITE_TAC[ARITH_RULE `2+l+11+64 = 77+l`; WORD_ADD_0; ADD_CLAUSES;
          WORD_RULE `word_add (word_add buf (word 64)) (word 1):int32 = word_add buf (word 65)`;
          WORD_RULE `word_add (word_add buf (word 64)) (word 2):int32 = word_add buf (word 66)`;
          WORD_RULE `word_add (word_add buf (word 64)) (word 13):int32 = word_add buf (word 77)`] THEN
        ASM_REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_8; DIMINDEX_32; ARITH;
                        READ_MEMORY_BYTES_TRIVIAL; LENGTH; num_of_bytelist] THEN
        CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[];
        (if empty then UNDISCH_TAC `cl:byte list = []` THEN DISCH_THEN(K ALL_TAC)
         else ALL_TAC) THEN finish `s63:riscvstate`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let copy = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN (fst(dest_exists(concl copy))) (LABEL_TAC "copy") copy) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC `255 < ctxlen` THENL
   [init false THEN MLDSA_SIGNING_BRANCH_TAC THEN
    RV32_IMAGE_STEPS_TAC exec [25;26] THEN finish `s26:riscvstate`;
    ASM_CASES_TAC `ctxlen = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN valid true;
      valid false]]);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_PREFIX  = assuming_proofs (fun () ->
  verify_shake256_prefix verify_shake256_65);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_PREFIX  = assuming_proofs (fun () ->
  verify_shake256_prefix verify_shake256_87);;
