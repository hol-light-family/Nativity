(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_dispatch.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let mldsa_prefix_full_tac exec jumps slots oid_bytes dispatch pointer_table records =
  let begin_tac =
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let plt = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
      X_CHOOSE_THEN (fst(dest_exists(concl plt))) (LABEL_TAC "copy") plt) THEN
    MAP_EVERY X_GEN_TAC [`prefix:int32`; `ph:int32`; `phlen:num`; `ctx:int32`; `ctxlen:num`;
                         `h:num`; `pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 32 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES;
                WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ctxlen MOD 4294967296 = ctxlen` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(word ctxlen:int32) = ctxlen /\ val(word phlen:int32) = phlen /\
                  val(word h:int32) = h` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD; MOD_LT; DIMINDEX_32]; ALL_TAC] in

  let init_tac =
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
                LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg)
              [`S0`; `S1`; `S2`; `S3`; `S4`; `S5`] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
     ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
        `addr_memset:num`; `addr_randombytes:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] in

  let early_return_tac badctx =
    (if badctx then ALL_TAC else SUBGOAL_THEN `~(h = 0) /\ ~(h <= 12)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    init_tac THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if badctx then ALL_TAC else
      RV32_IMAGE_STEPS_TAC exec [3;4] THEN MLDSA_SIGNING_BRANCH_TAC) THEN
    let i = if badctx then 3 else 5 in
    RV32_IMAGE_STEPS_TAC exec [i;i+1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[mld_domain_separation_prefix_length; mld_prehash_valid;
      MATCH_MP (SPEC `ra:int32` RISCV_JALR_ALIGNED_MASK_WORD) (ASSUME `aligned 4 (ra:int32)`)] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC] in

  let prologue_tac h =
    init_tac THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    let add th = FIRST_ASSUM(ASSUME_TAC o MATCH_MP th) in
    add (List.nth jumps h) THEN
    (if h = 0 then ALL_TAC else
      add (List.nth slots (h-1)) THEN
      add (List.nth oid_bytes (h-1))) THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    RV32_IMAGE_STEPS_TAC exec [3;4] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (5--12) THEN
    MP_TAC(SPECL [`pc:num`;`read events s12`]
      (List.nth dispatch h)) THEN
    ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s13" in

  (* Number of instructions in each digest length case, up to the success
     or failure join. ID zero jumps straight to the success join. *)
  let validate_tac h valid =
    if h = 0 then ALL_TAC else
    let len = List.nth [0;28;32;48;64;28;32;28;32;48;64;32;64] h in
    RV32_IMAGE_STEPS_TAC exec [14;15] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    if (valid && len = 48) || (not valid && len = 28) then
      RV32_IMAGE_STEPS_TAC exec [16] else ALL_TAC in

  let fetch_oid_tac h =
    let slot = mk_small_numeral(pointer_table + 4*(h-1)) in
    let at_slot = vsubst [slot,`slot:num`] `word(pc+slot):int32` in
    W(fun (asl,_) ->
      let read_a3 = `read A3 s44` in
      let base = rhs(concl(find (fun th -> can (check ((=) read_a3) o lhs) (concl th)) (map snd asl))) in
      let addr = list_mk_icomb "word_add" [base;`word 4294967292:int32`] in
      let eq = prove(mk_eq(addr,at_slot), REWRITE_TAC[WORD_ADD] THEN BITBLAST_TAC) in
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        rator(lhs(concl th)) = rator(vsubst [at_slot,`a:int32`]
                                `read (memory :> bytes32 a) s44`) then
        ASSUME_TAC(SUBS [SYM eq] th) else failwith "OID pointer") THEN
      RV32_IMAGE_STEPS_TAC exec [45] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[eq])) in

  let copy_tac x n =
    MLDSA_SIGNING_CALL_TAC exec "copy"
      [`read events s`; `pc:num`; `read A0 s`; `read A1 s`;
       `read A2 s`; x; `read RA s`] n in

  let content_tac h empty =
    RV32_IMAGE_STEPS_TAC exec (20--23) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if empty then ALL_TAC else
      RV32_IMAGE_STEPS_TAC exec (24--33) THEN
      RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 34 THEN
      copy_tac `num_of_bytelist cl` 35 THEN
      RV32_IMAGE_STEPS_TAC exec (36--40)) THEN
    RV32_IMAGE_STEPS_TAC exec [41] THEN MLDSA_SIGNING_BRANCH_TAC THEN
    if h = 0 then RV32_IMAGE_STEPS_TAC exec [66] else
    RV32_IMAGE_STEPS_TAC exec (42--44) THEN
    fetch_oid_tac h THEN
    RV32_IMAGE_STEPS_TAC exec (46--54) THEN
    let oid = mk_small_numeral(records + 4 + 16*(h-1)) in
    SUBGOAL_THEN (vsubst[oid,`oid:num`]`read A1 s54 = word(pc+oid)`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 55 THEN
    copy_tac (mk_comb(`num_of_bytelist`,
      mk_comb(`mld_prehash_oid`,mk_small_numeral h))) 56 THEN
    RV32_IMAGE_STEPS_TAC exec (57--60) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 61 THEN
    copy_tac `num_of_bytelist pl` 62 THEN
    RV32_IMAGE_STEPS_TAC exec (63--65) in

  let digest_size = [0;28;32;48;64;28;32;28;32;48;64;32;64] in

  let bytes_tac h empty =
    let l = if empty then `0` else `ctxlen:num` in
    let st = [`s78:riscvstate`; `prefix:int32`] in
    let ls = [`cl:byte list`; `pl:byte list`; l] in
    let th = if h = 0 then SPECL (st @ ls) MLDSA_SIGNING_PREFIX_PURE
             else SPECL (st @ [mk_small_numeral h] @ ls @
                         [mk_small_numeral(List.nth digest_size h)])
                      MLDSA_SIGNING_PREFIX_HASH in
    TRY DISCH_TAC THEN MP_TAC th THEN
    (if empty then
      SUBGOAL_THEN `cl:byte list = []` SUBST_ALL_TAC THENL [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC]
     else ALL_TAC) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; LENGTH; READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist; ARITH;
                    WORD_ZX_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] in

  let finish_tac h empty =
    RV32_IMAGE_STEPS_TAC exec (70--78) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[mld_domain_separation_prefix_length; mld_prehash_valid; mld_prehash_length;
      ARITH; MATCH_MP (SPEC `ra:int32` RISCV_JALR_ALIGNED_MASK_WORD) (ASSUME `aligned 4 (ra:int32)`)] THEN
    REPEAT CONJ_TAC THEN W(fun (_,w) ->
     if is_imp w || can (find_term ((=) `mld_domain_separation_prefix`)) w then
       bytes_tac h empty
     else if is_eq w && is_comb(rhs w) && is_comb(rator(rhs w)) &&
             name_of (rator(rator(rhs w))) = "APPEND" then MLDSA_SIGNING_TRACE_TAC
     else if is_eq w then REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE
     else DISCHARGE_MEMACCESS_INBOUNDS_TAC) in

  let key_tac h =
    let len = mk_small_numeral(List.nth digest_size h) in
    let bad_len = vsubst[len,`n:num`]`~(word phlen:int32 = word n)` in
    let positive =
      ASM_CASES_TAC `ctxlen = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        prologue_tac h THEN validate_tac h true THEN
        content_tac h true THEN finish_tac h true;
        SUBGOAL_THEN `~(word ctxlen:int32 = word 0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
        prologue_tac h THEN validate_tac h true THEN
        content_tac h false THEN finish_tac h false] in
    if h = 0 then positive else
    ASM_CASES_TAC (mk_eq(`phlen:num`,len)) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN positive;
      SUBGOAL_THEN bad_len ASSUME_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      prologue_tac h THEN validate_tac h false THEN
      RV32_IMAGE_STEPS_TAC exec [67;68] THEN
      finish_tac h false] in

    begin_tac THEN
    ASM_CASES_TAC `255 < ctxlen` THENL [early_return_tac true; ALL_TAC] THEN
    ASM_CASES_TAC `12 < h` THENL [early_return_tac false; ALL_TAC] THEN
    SUBGOAL_THEN (list_mk_disj (map (fun i -> mk_eq(`h:num`,mk_small_numeral i)) (0--12)))
      (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
      (ASM_ARITH_TAC :: map key_tac (0--12));;
