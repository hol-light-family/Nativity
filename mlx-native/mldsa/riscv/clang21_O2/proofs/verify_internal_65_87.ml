(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_entry_decode_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_entry_decode_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_body_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

(* The entry saves the message length in S5. Its only input reads are
   from the signature and memcpy region. In external-mu mode the caller
   supplies a 64-byte digest, regardless of the saved length. *)
let mldsa_verify_entry_without_message_range theorem tactic =
  let imports,contract = strip_forall(concl theorem) in
  let copy,call = dest_imp contract in
  let args,guarded = strip_forall call in
  let layout,execution = dest_imp guarded in
  let unused = `(m:int32,val(ml:int32))` in
  let named_constant name tm = is_const tm && fst(dest_const tm) = name in
  let message_ranges guard =
    match strip_comb guard with
    | all,[predicate;ranges] when named_constant "ALL" all ->
        (match strip_comb predicate with
         | nonoverlap,[_] when named_constant "nonoverlapping" nonoverlap ->
             (try mem unused (dest_list ranges) with Failure _ -> false)
         | _ -> false)
    | _ -> false in
  let guard =
    match filter message_ranges (conjuncts layout) with
    | [guard] -> guard
    | _ -> failwith "Expected one entry nonoverlap guard with message range" in
  let items = dest_list(rand guard) in
  let layout' = subst
    [mk_comb(rator guard,
             mk_list(filter ((<>) unused) items,type_of unused)),guard]
    layout in
  prove(list_mk_forall(imports,mk_imp(copy,
    list_mk_forall(args,mk_imp(layout',execution)))),tactic);;

let mldsa_verify_internal_large_full stmt entry_pc finish frame allocation
    pklen siglen cbytes zbytes columns bound local_sp
    entry entry_without_message_range body =
  let exec = MLDSA_SIGNING_EXEC ("verify_full_" ^ string_of_int entry_pc)
                                (entry_pc,finish) in
  let bottom = `bottom:int32` in
  let num = mk_small_numeral in
  let at bindings = vsubst (map (fun (n,tm) -> num n,tm) bindings) in
  let wordnum n = mk_comb(`word:num->int32`,num n) in
  let add a n = list_mk_icomb "word_add" [a;wordnum n]
  and sub a n = list_mk_icomb "word_sub" [a;wordnum n] in
  let incoming = add bottom frame in
  let base_offset = frame - 0x7f0 in
  let base = add bottom base_offset in
  let local = mk_comb(rator(lhs(snd(strip_forall(concl local_sp)))),incoming) in
  let offset a b = WORD_RULE(mk_eq(a,b)) in
  let reg i = parse_term("S" ^ string_of_int i) in
  let regs = map reg (0--9) in
  let saved = map (fun r -> mk_var(name_of r ^ "_init",`:int32`)) regs in
  let imports = [`ea:int32`;`el:num`;`ev:num`] in
  let addresses = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let params = [`pc:num`;`ra:int32`;`pk:int32`;`sig:int32`;`msg:int32`;`pre:int32`;
                `ext:int32`;`key:num->byte`;`sg:num->byte`;`p:byte list`;`m:byte list`;
                `external_mu:num`;`mr:int32`] in
  let ordinary = `(ext:int32) = word 0` in
  let packed = at [cbytes,`n:num`] `\j. (sg:num->byte)(n+j)` in
  let ctilde = at [cbytes,`n:num`] `num_of_bytelist(list_of_seq (sg:num->byte) n)` in
  let bad = vsubst [packed,`packed:num->byte`]
    (at [columns,`l:num`;bound,`b:num`]
      `~(mld_polyvec_chknorm l (mld_polyvec_unpack 640 mld_polyz_unpack_19 packed)
                              (word b) = word 0)`) in
  let stack_top = add bottom (frame - allocation) in
  let stack_cases = prove
   (`!w:int32. aligned 16 w ==>
       word_and w (word 0xffffffe0) = w \/
       word_and w (word 0xffffffe0) = word_sub w (word 16)`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
     `word_and w (word 15):int32 = word 0 ==>
       word_and w (word 0xffffffe0) = w \/
       word_and w (word 0xffffffe0) = word_sub w (word 16)`) THEN
    UNDISCH_TAC `aligned 16 (w:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`w:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]) in
  let geometry = WORD_ADD_0 ::
    [offset (sub incoming frame) bottom;
     offset (sub incoming (allocation+64)) (add bottom (frame-allocation-64));
     offset (sub incoming allocation) stack_top;
     offset (add base 0x7f0) incoming] @
    flat(map (fun i ->
      [offset (sub incoming (4*i)) (add bottom (frame-4*i));
       offset (add base (0x7f0-4*i)) (add bottom (frame-4*i))]) (1--11)) in
  let local_mask = REWRITE_CONV[local_sp;offset (sub incoming allocation) stack_top] local in
  let pick name th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      FIRST [ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC; NONOVERLAPPING_TAC THEN NO_TAC];
      DISCH_THEN(X_CHOOSE_THEN
        (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
  let run off entry_theorem =
    let sp = add bottom off in
    let fixes = geometry @ [offset (sub sp 5072) (add bottom (off-5072));
                           offset (add sp 32) (add bottom (off+32))] in
    let norm = fixes @ [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;LET_DEF;LET_END_DEF] in
    let tidy th = CONV_RULE (DEPTH_CONV BETA_CONV)
      (CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE norm th)) in
    let region a n s = vsubst [a,`a:int32`;num n,`n:num`;s,`s:riscvstate`]
      `read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq (f:num->byte) n)` in
    let byte_region a n s f = vsubst [f,`f:num->byte`] (region a n s) in
    let full_key s = byte_region `pk:int32` pklen s `key:num->byte`
    and full_sig s = byte_region `sig:int32` siglen s `sg:num->byte` in
    let entry_args =
      [`pc:num`;incoming;`ra:int32`;`sig:int32`;`msg:int32`;`word(LENGTH(m:byte list)):int32`;
       `pre:int32`;`word(LENGTH(p:byte list)):int32`;`pk:int32`;`ext:int32`;bad] in
    let apply label args state =
      REMOVE_THEN label (MP_TAC o SPECL args) THEN
      BETA_TAC THEN
      ASM_REWRITE_TAC(C_ARGUMENTS::C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::norm) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      RISCV_BIGSTEP_TAC exec state THEN
      W(fun (_,g) ->
        let head = fst(strip_comb g) in
        if is_const head && name_of head = "eventually" then ALL_TAC
        else failwith (label ^ " precondition: " ^ string_of_term g)) in
    pick "entry_trace" (tidy(SPECL entry_args
      (MATCH_MP (SPECL (`mc:int32`::imports) entry_theorem)
                (ASSUME `memcpy_full_contract mc ea el ev`)))) THEN
    pick "body_trace" (tidy(SPECL (`pc:num`::sp::base::tl params)
      (MATCH_MP (SPECL (`mc:int32`::`mf:int32`::imports) body)
                (CONJ (ASSUME `memcpy_full_contract mc ea el ev`)
                      (ASSUME `memset_full_contract mf ea el ev`))))) THEN
    EXISTS_TAC `APPEND (body_trace:(32 address_uarch_event)list) entry_trace` THEN
    X_GEN_TAC `e:(32 address_uarch_event)list` THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::addresses)
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    MAP_EVERY (fun tm -> SUBGOAL_THEN tm ASSUME_TAC THENL
      [REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] THEN ASM_REWRITE_TAC[];ALL_TAC])
      [full_key `s0:riscvstate`;full_sig `s0:riscvstate`] THEN
    SUBGOAL_THEN (byte_region `sig:int32` cbytes `s0:riscvstate` `sg:num->byte`)
      ASSUME_TAC THENL
     [REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] THEN
      ASM_SIMP_TAC[ARITH_RULE(at [cbytes,`n:num`;siglen,`len:num`] `j<n ==> j<len`)];
      ALL_TAC] THEN
    SUBGOAL_THEN (at [cbytes,`n:num`;zbytes,`size:num`]
      `!j. j<size ==> read(memory :> bytes8(word_add sig (word(n+j)))) s0 =
                               (sg:num->byte)(n+j)`) ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      UNDISCH_TAC (at [siglen,`len:num`]
        `!i. i<len ==> read(memory :> bytes8(word_add sig (word i))) s0 =
                        (sg:num->byte) i`) THEN
      DISCH_THEN(MP_TAC o SPEC (at [cbytes,`n:num`] `n+j`)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN MATCH_ACCEPT_TAC];
      ALL_TAC] THEN
    apply "entry_trace" ([`e:(32 address_uarch_event)list`;ctilde;packed;
                          `val(mf:int32)`;`val(mr:int32)`] @ saved) "s1" THEN
    RULE_ASSUM_TAC(tidy) THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    MAP_EVERY (fun tm ->
      SUBGOAL_THEN tm (ASSUME_TAC o REWRITE_RULE[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8]) THENL
       [ASM_REWRITE_TAC[] THEN NO_TAC ORELSE
        W(fun (_,g) -> failwith ("Entry frame read: " ^ string_of_term g));
        ALL_TAC])
      [full_key `s1:riscvstate`;full_sig `s1:riscvstate`] THEN
    apply "body_trace" (`APPEND (entry_trace:(32 address_uarch_event)list) e`::saved) "s2" THEN
    RULE_ASSUM_TAC(tidy) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(norm @ [GSYM APPEND_ASSOC;MEMACCESS_INBOUNDS_APPEND]) THEN
    REPEAT CONJ_TAC THEN
    FIRST [MLDSA_SIGNING_TRACE_TAC THEN NO_TAC;
           DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC THEN NO_TAC;
           MONOTONE_MAYCHANGE_TAC THEN NO_TAC] in
  let mode off ext_is_zero =
    let condition = if ext_is_zero then ordinary else mk_neg ordinary in
    RULE_ASSUM_TAC(fun th -> if concl th=condition then th else
      REWRITE_RULE[ASSUME condition] th) THEN
    run off (if ext_is_zero then entry else entry_without_message_range) in
  let cases off = ASM_CASES_TAC ordinary THENL [mode off true;mode off false] in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC frame THEN X_GEN_TAC bottom THEN
    REPEAT GEN_TAC THEN REWRITE_TAC(geometry @ [ALL;NONOVERLAPPING_CLAUSES]) THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    let lengths = [`LENGTH(p:byte list)`;`LENGTH(m:byte list)`] in
    MAP_EVERY (fun length ->
      SUBGOAL_THEN (vsubst [length,`n:num`] `val(word n:int32) = n`) ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT];
        ALL_TAC]) lengths THEN
    MP_TAC(SPEC stack_top stack_cases) THEN ANTS_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;
      REWRITE_TAC[offset (sub stack_top 16) (add bottom (frame-allocation-16))] THEN
      DISCH_THEN(DISJ_CASES_THEN (ASSUME_TAC o REWRITE_RULE[GSYM local_mask])) THENL
       [cases 5088;cases 5072]]);;

