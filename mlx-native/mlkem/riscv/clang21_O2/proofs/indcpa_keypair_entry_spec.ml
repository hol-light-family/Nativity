(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_stmt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;

let RV32_KEYPAIR_STACK_NONNULL_STMT =
 `!base:int32 n i. i<n /\ nonoverlapping (word 0,1) (base,n) ==> ~(word_add base (word i) = word 0)`;;

let RV32_KEYPAIR_STACK_NONNULL = assume_spec RV32_KEYPAIR_STACK_NONNULL_STMT;;

(* base is the bottom of the public worst-case frame. Upward displacement
   16 means that the unaligned mask did not consume an extra 16 bytes. *)
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_contracts.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_safety_contracts.ml";;

let RV32_INDCPA_KEYPAIR_ENTRY_RULE ?(functional=false) ?(safe=false) k local nested first restore stmt body =
  let depth = nested+local+16 and n = mk_small_numeral in
  let ptr i = if i=0 then `base:int32` else vsubst[n i,`n:num`] `word_add base (word n):int32` in
  let top = ptr depth and orig = REWRITE_RULE[if safe then rv32_indcpa_keypair_derand_safe_contract else rv32_indcpa_keypair_derand_full_contract] (ASSUME stmt) in
  let outer,b = strip_forall(concl orig) in let lib,ex = dest_imp b in
  let f,inner = dest_exists ex in let args,c = strip_forall inner in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let sr = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] in
  let name gap = "trace" ^ string_of_int gap in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let h = vsubst[n k,`k:num`] `mlkem_g(APPEND d [word k])` in
  let rho = mk_icomb(`FST:byte list#byte list->byte list`,h) and sigma = mk_icomb(`SND:byte list#byte list->byte list`,h) in
  let gstr = REWRITE_RULE[LENGTH_MLKEM_G] (SPEC rho BYTELIST_OF_NUM_OF_BYTELIST) in
  let back = WORD_RULE `word_sub (word_add x y) y:int32=x` in
  let reduce = REWRITE_CONV[back;mlkem512;mlkem768;mlkem1024] THENC RV32_KEYPAIR_LOCAL_NORM in
  let case gap =
    let bbase = ptr gap in let work = ptr(nested+gap) in
    let req,ens = dest_imp(rhs(concl(reduce(vsubst[top,`sp:int32`] c)))) in
    let actual = list_mk_comb(f,[`pk:int32`;`sk:int32`;`coins:int32`;`pc:num`;top;`ra:int32`;mk_comb(`num_of_bytelist`,rho)]) in
    let trace = list_mk_comb(f,[`pk:int32`;`sk:int32`;`coins:int32`;`pc:num`;`base:int32`;`ra:int32`;mk_comb(`num_of_bytelist`,rho)]) in
    let ca = mk_imp(mk_conj(mk_comb(`aligned 32:int32->bool`,bbase),req),subst[trace,actual] ens) in
    let ca = list_mk_forall(outer,mk_imp(lib,mk_exists(f,list_mk_forall(map(fun a -> if a=`sp:int32` then `base:int32` else a) args,ca)))) in
    let mask = prove(vsubst[bbase,`p:int32`;ptr(nested+16),`before:int32`;work,`after:int32`]
      `aligned 32 (p:int32) ==> word_and before (word 4294967264) = after:int32`,
      REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    let norm = REWRITE_CONV[back;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC REWRITE_CONV[WORD_ADD_0] in
    let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
    prove(rv32_keypair_block_stmt functional ca,REPEAT GEN_TAC THEN DISCH_THEN(fun lib -> bind "body" (MATCH_MP(SPEC_ALL body) lib)) THEN
      RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;C_ARGUMENTS;C_RETURN;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
      STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
      MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("saved_"^name_of r) r) sr THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
       [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
      RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
      RV32_IMAGE_STEPS_TAC exec (1--first) THEN normal THEN FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP mask th])) THEN
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s" ^ string_of_int first,`:riscvstate`)) THEN
      REMOVE_THEN "body" (MP_TAC o CONV_RULE reduce o RV32_KEYPAIR_BLOCK_SPEC (mk_var("s" ^ string_of_int first,`:riscvstate`))
        [bbase;`pk:int32`;`sk:int32`;`coins:int32`;`d:byte list`;rho;sigma;`pc:num`;`val(mr:int32)`]) THEN
      ASM_REWRITE_TAC[PAIR;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST [MATCH_MP_TAC(SPECL[`base:int32`;n depth] RV32_KEYPAIR_STACK_NONNULL) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
      RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(first+1)) THEN
      RV32_IMAGE_STEPS_TAC exec ((first+2)--(first+1+restore)) THEN normal THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
       [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
        REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM gstr] THEN
          ABBREV_TAC(mk_eq(`hv:num`,mk_comb(`num_of_bytelist`,rho))) THEN UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
        MONOTONE_MAYCHANGE_TAC]) in
  let cases = map (fun gap -> gap,case gap) [0;16] in
  let base = vsubst[n depth,`n:num`] `word_sub sp (word n):int32` in
  let trace gap = list_mk_comb(mk_var(name gap,type_of f),[`pk:int32`;`sk:int32`;`coins:int32`;`pc:num`;base;`ra:int32`;`h:num`]) in
  let witness = list_mk_abs([`pk:int32`;`sk:int32`;`coins:int32`;`pc:num`;`sp:int32`;`ra:int32`;`h:num`],
    mk_cond(`aligned 32 (sp:int32)`,trace 16,trace 0)) in
  let select gap =
    let flag = if gap=16 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)` in
    let al = prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,flag),mk_comb(`aligned 32:int32->bool`,vsubst[base,`base:int32`](ptr gap))),
                   REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    REMOVE_THEN (name gap) (MP_TAC o SPECL(map(fun a -> if a=`sp:int32` then base else a) (if functional then tl args else args))) THEN
    ASM_SIMP_TAC[al;WORD_RULE `word_add (word_sub x y) y:int32=x`;mlkem512;mlkem768;mlkem1024] in
  let target = if functional then subst[`rv32_indcpa_keypair_derand_correct_contract`,`rv32_indcpa_keypair_derand_full_contract`;
    `memset_contract`,`memset_full_contract`;`memcpy_contract`,`memcpy_full_contract`] stmt else stmt in
  prove(target,REWRITE_TAC[rv32_indcpa_keypair_derand_full_contract;rv32_indcpa_keypair_derand_correct_contract;rv32_indcpa_keypair_derand_safe_contract] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib -> MAP_EVERY(fun (gap,th) -> bind (name gap) (MATCH_MP(SPEC_ALL th) lib)) cases) THEN
    (if functional then ALL_TAC else EXISTS_TAC witness) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE reduce) THEN
    ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [select 16;select 0]);;
