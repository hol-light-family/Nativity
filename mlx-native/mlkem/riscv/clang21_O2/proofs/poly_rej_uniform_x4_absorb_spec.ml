(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_image.ml";;

let RV32_REJ_ABSORB4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake128x4_absorb_once";;

let RV32_REJ_X4_ABSORB34_PROOF () =
  let all f = map f (0--3) in
  let ptr j = mk_var("d"^string_of_int j,`:int32`) in
  let a j = if j=0 then `a:int32` else vsubst[mk_small_numeral(200*j),`off:num`] `word_add a (word off):int32` in
  let data j = vsubst[ptr j,`d:int32`;a j,`p:int32`;mk_comb(`m:num->num`,mk_small_numeral j),`v:num`] in
  let pred l = mk_abs(`s:riscvstate`,list_mk_conj l) in
  let inp = mk_list(all(fun j -> mk_pair(ptr j,`34`)),`:int32#num`) in
  let at = vsubst[inp,`inp:(int32#num)list`;`[(a:int32),800;word_sub sp (word 48):int32,48]`,`ws:(int32#num)list`] in
  let args = mk_list([`a:int32`] @ all ptr @ [`word 34:int32`],`:int32`) in
  let req = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 (sp:int32) /\
    aligned 4 (ra:int32) /\ aligned 4 (mf:int32) /\ PAIRWISE nonoverlapping ws /\
    ALLPAIRS nonoverlapping ws (APPEND inp [word pc:int32,libmlkem_size;ea,el])` in
  let pre = pred([`ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc (val(mf:int32)) mr)`;
    `read PC s=word(pc+mlkem_shake128x4_absorb_once)`;`read SP s=sp`;`read RA s=ra`;
    vsubst[args,`args:int32 list`] `C_ARGUMENTS args s`;`read(memory :> bytes(ea,el)) s=ev`;`read events s=e`] @
    all(fun j->data j `read(memory :> bytes(d:int32,34)) s=v`)) in
  let public = [`a:int32`] @ all ptr @ [`pc:num`;`word_sub sp (word 48):int32`;`ra:int32`] in
  let f = mk_var("f",itlist mk_fun_ty (map type_of public) `:(32 address_uarch_event)list`) in
  let post = pred([`read PC s=ra`] @
    all(fun j->data j `read(memory :> bytes(p:int32,200)) s=val(keccak_absorb_once_state 168 31 34 v)`) @
    [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`] (at
      `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
          (APPEND inp (APPEND ws [ea,el;word(pc+got_memset),4])) ws`)]) in
  let intro = [`e:(32 address_uarch_event)list`;`a:int32`] @ all ptr @
              [`m:num->num`;`pc:num`;`mc:num`;`mr:num`] in
  let stmt = list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],
    mk_imp(`memset_full_contract mf ea el ev`,mk_exists(f,list_mk_forall(intro@[`sp:int32`;`ra:int32`],
       mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;
          `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(a:int32,800);
                                                    memory :> bytes(word_sub sp (word 48):int32,48)]`]))))) in
  let exec = RV32_REJ_ABSORB4_EXEC in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun ext->witness "clear"
      (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext)) THEN
    witness "core" RV32_REJ_X4_ABSORB34_CORE THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN MAP_EVERY X_GEN_TAC intro THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALL;PAIRWISE;ALLPAIRS;APPEND;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (parse_term("S"^string_of_int j))) (0--5) THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--17) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 18 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s18:riscvstate` THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET th))) THEN
    USE_THEN "clear" (MP_TAC o SPECL[`read events s18`;`pc:num`;`a:int32`;`word 0:int32`;`word 800:int32`;`read RA s18`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC exec "s19" THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes(a,800)) s19=0` ASSUME_TAC THENL
     [MATCH_MP_TAC RV32_ABSORB_ZERO THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY(fun j ->
      MP_TAC(SPECL[`a:int32`;`800`;`0`;mk_small_numeral(200*j);`200`;`s19:riscvstate`] RV32_ABSORB_SLICE) THEN
      ASM_REWRITE_TAC[ARITH;WORD_ADD_0;DIV_0;MOD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC) (0--3) THEN
    RV32_IMAGE_STEPS_TAC exec (20--35) THEN RV32_JALR_STEP_TAC exec `word(pc+mlk_keccak_absorb_once_x4):int32` 36 THEN
    RV32_RANDOM_CALL_TAC exec "core" ([`read events s`;`a:int32`] @ all ptr @
      [`m:num->num`;`pc:num`;`word_add sp (word 48):int32`;`ra:int32`]) 37 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32=sp`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN W(fun (_,w)->let _,b=dest_exists w in
      EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
    REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_REJ_X4_ABSORB34 = assuming_proofs RV32_REJ_X4_ABSORB34_PROOF;;
