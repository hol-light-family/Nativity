(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_filter_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_shake_fields_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake128_squeezeblocks_rule_spec.ml";;

let RV32_REJ_SQUEEZE_XOF_STMT =
 `!m b n. keccak_squeeze m (rv32_rej_xof_state b n)=rv32_rej_xof_state b (n+m)`;;

let RV32_REJ_SQUEEZE_XOF = assume_spec RV32_REJ_SQUEEZE_XOF_STMT;;

let rv32_rej_scalar_ws = `[r:int32,512;word_sub sp (word 304),304;sp,712]`;;
let rv32_rej_scalar_req = `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\
   aligned 32 (sp:int32) /\ aligned 2 (r:int32) /\ LENGTH(b:byte list)=34 /\
   PAIRWISE nonoverlapping [r,512;word_sub sp (word 304),1016;word pc,libmlkem_size]`;;
let rv32_rej_scalar_frame = `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;S3;S4;S5;S6;S7;S8] ,,
    MAYCHANGE [memory :> bytes(r,512);memory :> bytes(word_sub sp (word 304),304);memory :> bytes(sp,712)]`;;
let rv32_rej_scalar_image = `ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr)`;;
let rv32_rej_scalar_sponge n=vsubst[n,`n:num`]
    `read(memory :> bytes(word_add sp (word 512),200)) s=val(rv32_rej_xof_state b n)`;;
let rv32_rej_scalar_data n=map(vsubst[n,`n:num`])
  [`read S4 s=word(LENGTH(rv32_rej_samples b n))`;
   `read(memory :> bytes(r,2*LENGTH(rv32_rej_samples b n))) s=num_of_wordlist(rv32_rej_samples b n)`];;
let rv32_rej_scalar_need n=vsubst[n,`n:num`] `LENGTH(rv32_rej_samples b n)<256`;;

let rv32_rej_scalar_round_rule initial =
  let n=if initial then `0` else `n:num` and next=if initial then `0` else `n+1` in
  let before=if initial then `0` else `3+n` and after=if initial then `3` else `3+(n+1)` in
  let field=if initial then `rv32_rej_stream_fields b 0` else `rv32_rej_refill_fields b n` in
  let pred cs=mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let public=[`r:int32`;`sp:int32`;`b:byte list`;`pc:num`] @ (if initial then [] else [n]) in
  let f=mk_var("f",itlist mk_fun_ty(map type_of public) `:(32 address_uarch_event)list`) in
  let req=list_mk_conj(rv32_rej_scalar_req::(if initial then [] else [rv32_rej_scalar_need n])) in
  let pre=pred([rv32_rej_scalar_image;rv32_rej_reg `PC` (rv32_rej_pc(if initial then 0xb4b4 else 0xb574));
                `read SP s=sp`;`read events s=e`;rv32_rej_scalar_sponge before] @
    if initial then [`read S1 s=r`] else rv32_rej_scalar_setup @ rv32_rej_scalar_data n) in
  let post=pred([rv32_rej_reg `PC` (mk_cond(rv32_rej_scalar_need next,rv32_rej_pc 0xb574,rv32_rej_pc 0xb5f8));
     mk_imp(rv32_rej_scalar_need next,list_mk_conj rv32_rej_scalar_setup);rv32_rej_scalar_sponge after] @
     rv32_rej_scalar_data next @ [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`;
       rv32_rej_scalar_ws,`ws:(int32#num)list`]
       `?es. read events s=APPEND es e /\ es=tr /\
             memaccess_inbounds es (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`]) in
  let stmt=mk_exists(f,list_mk_forall(`e:(32 address_uarch_event)list`::public @ [`mc:num`;`mf:num`;`mr:num`],
    mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;rv32_rej_scalar_frame]))) in
  if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "Open scalar round";
  let sim=RV32_REJ_SCALAR_EXEC and env=if initial then 6 else 5 in
  let sq=if initial then RV32_SHAKE128_SQUEEZE_3_FULL else RV32_SHAKE128_SQUEEZE_1_FULL in
  let state i=mk_var("s"^string_of_int i,`:riscvstate`) in
  let ev i=mk_comb(`read events`,state i) in
  let fix=[KECCAK_READ_STATE;RV32_REJ_SQUEEZE_XOF;ADD_CLAUSES;ARITH_RULE `(3+n)+1=3+(n+1)`] in
  let apply i th =
    MP_TAC(CONV_RULE RV32_REJ_NORM_CONV (REWRITE_RULE fix th)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC sim ("s"^string_of_int i) in
  prove(stmt, X_CHOOSE_THEN(mk_var("sq",type_of(fst(dest_exists(concl sq))))) (LABEL_TAC "squeeze") sq THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;APPEND;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC sim (1--(env-1)) THEN
    RV32_JALR_STEP_TAC sim `word(pc+mlkem_shake128_squeezeblocks):int32` env THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state env) THEN
    USE_THEN "squeeze" (fun th->apply (env+1) (SPECL[ev env;`word_add sp (word 512):int32`;`sp:int32`;
       vsubst[before,`n:num`] `rv32_rej_xof_state b n`;`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;
       rv32_rej_pc(if initial then 0xb4cc else 0xb588)] th)) THEN
    FIRST_ASSUM(SUBST_ALL_TAC o check(fun th->let l,_=dest_eq(concl th) in is_var l && type_of l=`:(32 address_uarch_event)list`)) THEN
    MP_TAC(REWRITE_RULE fix (SPECL([`sp:int32`;`b:byte list`] @ (if initial then [] else [n]) @ [state(env+1)])
           (if initial then RV32_REJ_INITIAL_FIELDS else RV32_REJ_REFILL_FIELDS))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN(mk_eq(mk_comb(`LENGTH:(12 word)list->num`,field),mk_small_numeral(if initial then 336 else 112))) ASSUME_TAC THENL
     [REWRITE_TAC[rv32_rej_stream_fields;rv32_rej_refill_fields;LENGTH_WORDLIST_OF_NUM;ARITH];ALL_TAC] THEN
    apply (env+2) (SPECL([ev(env+1);`r:int32`;`sp:int32`] @ (if initial then [] else [`rv32_rej_samples b n`]) @
        [field;`pc:num`]) (if initial then RV32_REJ_SCALAR_INITIAL_FILTER else RV32_REJ_SCALAR_REFILL_FILTER)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM rv32_rej_samples;GSYM RV32_REJ_SAMPLES_APPEND]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [DISCH_TAC THEN FIRST_ASSUM(fun th -> MAP_EVERY ASSUME_TAC(CONJUNCTS(MP th (ASSUME(rv32_rej_scalar_need next))))) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
          (lhs(hd(conjuncts b))))) THEN REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];MONOTONE_MAYCHANGE_TAC]);;

let RV32_REJ_SCALAR_INITIAL_ROUND = assuming_proofs (fun () -> rv32_rej_scalar_round_rule true);;
let RV32_REJ_SCALAR_REFILL_ROUND = assuming_proofs (fun () -> rv32_rej_scalar_round_rule false);;
