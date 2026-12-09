(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let incoming = `word_add bottom (word 29856):int32`
  and base = `word_add bottom (word 27824):int32` in
  let register i = mk_var("S" ^ string_of_int i ^ "_init",`:int32`) in
  let regs = map (fun i -> parse_term("S" ^ string_of_int i)) (0--11) in
  let actual = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let sp_choice = prove
   (`!bottom:int32. aligned 16 bottom ==>
       mldsa_verify44_local_sp (word_add bottom (word 29856)) =
          word_add bottom (word 5072) \/
       mldsa_verify44_local_sp (word_add bottom (word 29856)) =
          word_add bottom (word 5088)`,
    GEN_TAC THEN REWRITE_TAC[mldsa_verify44_local_sp;aligned;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`bottom:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(BITBLAST_RULE
      `word_and bottom (word 15):int32=word 0 ==>
       word_and (word_sub (word_add bottom (word 29856)) (word 24768)) (word 4294967264) =
         word_add bottom (word 5072) \/
       word_and (word_sub (word_add bottom (word 29856)) (word 24768)) (word 4294967264) =
         word_add bottom (word 5088)`) THEN MESON_TAC[]) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM APPEND_ASSOC;APPEND] in
  let pick n th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
       ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
        W(fun (_,g) -> print_term g;failwith n));
      DISCH_THEN(X_CHOOSE_THEN (mk_var(n,`:(32 address_uarch_event)list`)) (LABEL_TAC n))] in
  let normal = `(ext:int32)=word 0` in
  let run off mode =
    let local = vsubst[mk_small_numeral off,`off:num`] `word_add bottom (word off):int32` in
    let decr n d = BITBLAST_RULE(vsubst
        [mk_small_numeral n,`n:num`;mk_small_numeral d,`d:num`;mk_small_numeral(n-d),`dst:num`]
        `word_sub (word_add bottom (word n)) (word d):int32 = word_add bottom (word dst)`) in
    let offsets = WORD_ADD_0::map (decr 29856) ([29856;24784] @ map (fun i -> 4*i) (1--13)) @ [decr off 5072] in
    let frame_norm th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE(offsets @ norm) th) in
    let restore sb =
      SUBGOAL_THEN (vsubst[sb,`s:riscvstate`]
        `ALL (\(a,b). bytes_loaded s a b)
           (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
        ASSUME_TAC THENL
         [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] in
    RULE_ASSUM_TAC(fun th -> if concl th=mode then th else REWRITE_RULE[ASSUME mode] th) THEN
    REWRITE_TAC offsets THEN
    pick "entry" (frame_norm(SPECL
      [`pc:num`;incoming;`ra:int32`;`sig:int32`;`msg:int32`;`word(LENGTH(m:byte list)):int32`;
       `pre:int32`;`word(LENGTH(p:byte list)):int32`;`pk:int32`;`ext:int32`]
      MLDSA_VERIFY_INTERNAL_44_ENTRY)) THEN
    let body = MATCH_MP (SPECL [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
       MLDSA_VERIFY_INTERNAL_44_BODY)
       (ASSUME `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev`) in
    pick "body" (frame_norm(SPECL
      [`pc:num`;local;base;`ra:int32`;`pk:int32`;`sig:int32`;`msg:int32`;`pre:int32`;
       `ext:int32`;`key:num->byte`;`sg:num->byte`;`p:byte list`;`m:byte list`;
       `external_mu:num`;`mr:int32`] body)) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;C_ARGUMENTS;C_RETURN] THEN
    ASM_REWRITE_TAC[] THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
      [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::actual) MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
       ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `!i. i<32 ==> read(memory :> bytes8(word_add sig (word i))) s0 = (sg:num->byte) i`
      ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i<32 ==> i<2420`];ALL_TAC] THEN
    REMOVE_THEN "entry" (MP_TAC o SPECL ([`e:(32 address_uarch_event)list`;`sg:num->byte`] @ actual @ map register (0--11))) THEN
    ASM_REWRITE_TAC(C_ARGUMENTS::MAYCHANGE_REGS_PERMITTED_BY_ABI::LET_DEF::LET_END_DEF::offsets @ norm) THEN
    let pending = W(fun (_,g) -> if is_const(fst(strip_comb g)) &&
        name_of(fst(strip_comb g))="eventually" then ALL_TAC
        else (print_term g;print_newline ();ALL_TAC)) in
    CONV_TAC NUM_REDUCE_CONV THEN RISCV_BIGSTEP_TAC exec "s1" THEN pending THEN restore `s1:riscvstate` THEN
    REMOVE_THEN "body" (fun th -> FIRST_ASSUM (fun old ->
      if is_eq(concl old) && lhs(concl old) = `read events s1`
      then MP_TAC(REWRITE_RULE[old] (SPECL (`read events s1`::map register (0--11)) th))
      else failwith "entering events")) THEN
    ASM_REWRITE_TAC(C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::offsets @ norm) THEN
    CONV_TAC NUM_REDUCE_CONV THEN RISCV_BIGSTEP_TAC exec "s2" THEN pending THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(offsets @ norm) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    W(fun (_,g) -> print_term g;print_newline ();ALL_TAC) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 29856 THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;
    WORD_RULE `word_sub (word_add bottom (word 29856)) (word 29856):int32 = bottom`] THEN STRIP_TAC THEN RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  MP_TAC(SPEC `bottom:int32` sp_choice) THEN ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  let cases off = ASM_CASES_TAC normal THENL [run off normal;run off (mk_neg normal)] in
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [cases 5072;cases 5088]);;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY44_MU = prove
 (`!ext key prelen pre mlen m mu.
      pre < 2 EXP (8 * prelen) /\ m < 2 EXP (8 * mlen)
      ==> mldsa_verify44_mu ext key (bytelist_of_num prelen pre)
            (bytelist_of_num mlen m) mu =
          if ext = word 0 then mld_verify_mu 1312 key prelen pre mlen m
          else mu`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MLDSA_VERIFY44_MU_VERIFY_MU; LENGTH_BYTELIST_OF_NUM] THEN
    ASM_SIMP_TAC[MLD_RV32_BYTELIST_OF_NUM_INV];
    ASM_REWRITE_TAC[mldsa_verify44_mu]]);;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["msg",`m:int32`;
    "m",mld_rv32_vars `bytelist_of_num mlen u_M`;
    "p",mld_rv32_vars `bytelist_of_num prelen u_PRE`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`;
    "external_mu",mld_rv32_vars `u_M MOD 2 EXP 512`]
   (Some `\D. \sig m mlen pre prelen pk ext sigb pkb M PRE (mf:int32) pc base
     ra. D pc (word_add base (word 29856)) ra pk sig m pre ext pkb sigb
     (bytelist_of_num prelen PRE) (bytelist_of_num mlen M) (M MOD 2 EXP 512)
     mr`)
   [mld_rv32_vars `u_M < 2 EXP (8 * mlen)`;
    mld_rv32_vars `u_PRE < 2 EXP (8 * prelen)`]
   []
   (MLD_RV32_POST_TAC (MLD_RV32_CASES_TAC `ext:int32 = word 0`)
     [mldsa_verify44_ok; MLD_RV32_VERIFY44_MU]));;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
