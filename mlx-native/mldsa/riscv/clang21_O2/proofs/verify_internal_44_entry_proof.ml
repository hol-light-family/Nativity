(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_entry_spec.ml";;

let MLDSA_VERIFY44_WORD_BYTES = prove
 (MLDSA_VERIFY44_WORD_BYTES_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read(memory :> bytes(a,4)) s = val(v:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int32->num`) THEN
    REWRITE_TAC[BYTES32_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`a:int32`;`4`;`val(v:int32)`;`k:num`;`s:riscvstate`]
      READ_MEMORY_BYTES8_OF_NUM) THEN ASM_REWRITE_TAC[word_subword] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let MLDSA_VERIFY_INTERNAL_44_ENTRY = prove
 (MLDSA_VERIFY_INTERNAL_44_ENTRY_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let stack_choice = prove
   (`!w:int32. aligned 16 w ==>
       word_and w (word 4294967264) = w \/
       word_and w (word 4294967264) = word_sub w (word 16)`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
     `word_and w (word 15):int32=word 0 ==>
      word_and w (word 4294967264)=w \/
      word_and w (word 4294967264)=word_sub w (word 16)`) THEN
    UNDISCH_TAC `aligned 16 (w:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`w:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]) in
  let pack_byte j =
    let x = el j [`a:byte`;`b:byte`;`c:byte`;`d:byte`] in
    BITBLAST_RULE (vsubst [x,`u:byte`;mk_small_numeral(8*j),`n:num`]
      `word_subword
         (word_or
           (word_or (word_shl (word_zx (d:byte):int32) 24) (word_shl (word_zx (c:byte)) 16))
           (word_or (word_shl (word_zx (b:byte)) 8) (word_zx (a:byte))))
         (n,8) = (u:byte)`) in
  let byte_proofs = map pack_byte (0--3) in
  let byte_out local k =
    let off = 0x5c40 + 4*(k/4) in
    let addr = vsubst [local,`sp:int32`;mk_small_numeral off,`off:num`]
      `word_add sp (word off):int32` in
    let addr_eq = BITBLAST_RULE (vsubst [local,`sp:int32`;mk_small_numeral off,`off:num`;
        mk_small_numeral(k mod 4),`j:num`;mk_small_numeral(0x5c40+k),`out:num`]
      `word_add (word_add sp (word off)) (word j):int32 = word_add sp (word out)`) in
    let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC NUM_REDUCE_CONV in
    let left = rhs(concl(norm(vsubst[addr,`a:int32`] `read(memory :> bytes32 a) s117`))) in
    W(fun (asl,_) ->
      let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                   rhs(concl(norm(lhs(concl th)))) = left) asl) in
      MP_TAC(SPEC (mk_small_numeral(k mod 4))
           (MATCH_MP MLDSA_VERIFY44_WORD_BYTES (CONV_RULE(LAND_CONV norm) th)))) THEN
    REWRITE_TAC[addr_eq;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[el (k mod 4) byte_proofs] in
  X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 24784 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  let stack_slots = map (fun n -> BITBLAST_RULE (vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral(24784-n),`m:num`]
      `word_sub (word_add bottom (word 24784)) (word n):int32 = word_add bottom (word m)`))
    ([24784;24768] @ map (fun i -> 4*i) (1--13)) in
  let stack_rules = WORD_ADD_0::stack_slots in
  REWRITE_TAC(ALL::NONOVERLAPPING_CLAUSES::stack_rules) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32) /\ aligned 16 (word_add bottom (word 16):int32)`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `word_add bottom (word 16):int32` stack_choice) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add bottom (word 16)) (word 16):int32=bottom`] THEN
  DISCH_THEN DISJ_CASES_TAC THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAP;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    LET_DEF;LET_END_DEF;mldsa_verify44_local_sp] THEN REWRITE_TAC stack_rules THEN
   ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
     ASSUME_TAC THENL
    [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
   RV32_IMAGE_STEPS_TAC exec [1] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[BITBLAST_RULE
     `word_add (word_add bottom (word 24784)) (word 4294965264):int32 =
       word_add bottom (word 22752)`]) THEN
   RV32_IMAGE_STEPS_TAC exec (2--18) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[BITBLAST_RULE
     `word_sub (word_add bottom (word 22752)) (word 22736):int32 =
       word_add bottom (word 16)`]) THEN
   RV32_IMAGE_STEPS_TAC exec (19--26) THEN
   let snap j = FIRST_ASSUM(fun th ->
     let r = SPEC (mk_small_numeral j) th in
     if can (find_term (fun t -> is_const t && name_of t = "bytes8")) (concl r)
       then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0](CONV_RULE NUM_REDUCE_CONV r)) else failwith "signature byte") in
   MAP_EVERY snap (0--31) THEN
   RV32_IMAGE_STEPS_TAC exec (27--117) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
   TRY(DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
   W(fun (asl,goal) -> if is_forall goal then
     let th = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = `read SP s117`) asl) in
     let local = rhs(concl th) in
     CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THENL map (byte_out local) (0--31)
     else ALL_TAC) THEN W(fun (_,g) -> print_term g;print_newline ();ALL_TAC)));;
