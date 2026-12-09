(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_append_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_dispatch_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_squeeze_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_shake_fields_spec.ml";;

let RV32_REJ_SAMPLE_COUNT_STMT =
 `!b n. LENGTH(rv32_rej_samples b n)<=256`;;

let RV32_REJ_SAMPLE_COUNT = assume_spec RV32_REJ_SAMPLE_COUNT_STMT;;

let rv32_rej_four f = map f (0--3);;
let rv32_rej_seed j = rv32_rej_lane j `inp:num->byte list`;;
let rv32_rej_round_samples n j = list_mk_comb(`rv32_rej_samples`,[rv32_rej_seed j;n]);;
let rv32_rej_round_count n j = mk_comb(`LENGTH:int16 list->num`,rv32_rej_round_samples n j);;
let rv32_rej_round_need n j = mk_binop `(<):num->num->bool` (rv32_rej_round_count n j) `256`;;
let rv32_rej_round_more n = list_mk_disj(rv32_rej_four(rv32_rej_round_need n));;

let rv32_rej_round_data n =
  rv32_rej_four(fun j->rv32_rej_reg (el j rv32_rej_count_regs) (mk_comb(`word:num->int32`,rv32_rej_round_count n j))) @
  rv32_rej_four(fun j->vsubst[rv32_rej_out j,`p:int32`;rv32_rej_round_samples n j,`ys:int16 list`]
        `read(memory :> bytes(p,2*LENGTH(ys:int16 list))) s=num_of_wordlist ys`);;

let rv32_rej_round_sponge i = rv32_rej_four(fun j ->
  vsubst[rv32_rej_at `sp:int32` (32+200*j),`p:int32`;rv32_rej_seed j,`b:byte list`;i,`i:num`]
    `read(memory :> bytes(p,200)) s=val(rv32_rej_xof_state b i)`);;

let rv32_rej_round_setup n =
  let sp=`sp:int32` and reg=rv32_rej_reg in
  [reg `S1` (rv32_rej_out 3);reg `S2` (rv32_rej_out 2);reg `T0` (rv32_rej_at sp 833);
   reg `S7` `word 166:int32`;reg `S8` `word 255:int32`;reg `S9` `word 3328:int32`] @
  map(fun (i,j)->vsubst[rv32_rej_at sp i,`p:int32`;rv32_rej_out j,`o1:int32`]
        `read(memory :> bytes32 p) s=o1`) [12,0;16,1] @
  rv32_rej_four(fun j -> reg (el j rv32_rej_flag_regs) (mk_cond(rv32_rej_round_need n j,`word 1:int32`,`word 0:int32`)));;

let rv32_rej_round_writes = mk_list(rv32_rej_four(fun j -> mk_pair(rv32_rej_out j,`512`)) @
                                    [`word_sub sp (word 336):int32,3216`],`:int32#num`);;

let rv32_rej_round_req =
  vsubst[rv32_rej_round_writes,`ws:(int32#num)list`] `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\
   aligned 32 (sp:int32) /\ PAIRWISE nonoverlapping (APPEND (ws:(int32#num)list) [word pc,libmlkem_size])`;;

let rv32_rej_round_frame =
  let writes = mk_list(map (fun r -> vsubst[r,`z:int32#num`] `memory :> bytes(z:int32#num)`)
                  (dest_list rv32_rej_round_writes),type_of `memory :> bytes(z:int32#num)`) in
  vsubst[writes,`ms:((riscvstate,num)component)list`]
     `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE (ms:((riscvstate,num)component)list)`;;

let RV32_REJ_ROUND_BASE_TAC =
  ABBREV_TAC `lo=word_sub sp (word 336):int32` THEN
  SUBGOAL_THEN `sp=word_add lo (word 336):int32` SUBST_ALL_TAC THENL
   [EXPAND_TAC "lo" THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE RV32_REJ_NORM_CONV) THEN CONV_TAC RV32_REJ_NORM_CONV;;

let rv32_rej_round_rule initial =
  let all = rv32_rej_four and sp=`sp:int32` and pc=`pc:num` and jj=`j:num` in
  let n = if initial then `0` else `n:num` and next = if initial then `0` else `n+1` in
  let before = if initial then `0` else `3+n` and after = if initial then `3` else `3+(n+1)` in
  let field = if initial then `\j. rv32_rej_stream_fields ((inp:num->byte list) j) 0`
                         else `\j. rv32_rej_refill_fields ((inp:num->byte list) j) n` in
  let state = mk_abs(jj,vsubst[before,`bn:num`] `rv32_rej_xof_state ((inp:num->byte list) j) bn`) in
  let image = `ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr)` in
  let cc = mk_abs(jj,vsubst[next,`n1:num`] `LENGTH(rv32_rej_samples ((inp:num->byte list) j) n1)`) in
  let pred l=mk_abs(`s:riscvstate`,list_mk_conj l) in
  let req = list_mk_conj(rv32_rej_round_req::
    all(fun j->vsubst[rv32_rej_out j,`p:int32`;rv32_rej_seed j,`b:byte list`] `aligned 2 (p:int32) /\ LENGTH(b:byte list)=34`)) in
  let pre = pred([image;rv32_rej_reg `PC` (rv32_rej_pc(if initial then 0xaf04 else 0xb178));
                  `read SP s=sp`;`read events s=e`] @ rv32_rej_round_sponge before @
        if initial then all(fun j->rv32_rej_reg (el j rv32_rej_output_regs) (rv32_rej_out j))
        else rv32_rej_round_setup n @ rv32_rej_round_data n) in
  let public = all rv32_rej_out @ [sp;`inp:num->byte list`;pc] @ (if initial then [] else [n]) in
  let f = mk_var("f",itlist mk_fun_ty (map type_of public) `:(32 address_uarch_event)list`) in
  let post = pred([rv32_rej_reg `PC` (mk_cond(rv32_rej_round_more next,rv32_rej_pc 0xb178,rv32_rej_pc 0xb3f0));
      mk_imp(rv32_rej_round_more next,list_mk_conj(rv32_rej_round_setup next))] @
      rv32_rej_round_sponge after @ rv32_rej_round_data next @
      [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`;rv32_rej_round_writes,`ws:(int32#num)list`]
       `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
              (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`]) in
  let stmt = mk_exists(f,list_mk_forall(`e:(32 address_uarch_event)list`::public @ [`mc:num`;`mf:num`;`mr:num`],
      mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;rv32_rej_round_frame]))) in
  let sq = if initial then RV32_REJ_X4_SQUEEZE_3 else RV32_REJ_X4_SQUEEZE_1 in
  let env = if initial then 10 else 16 in
  let s n = mk_var("s"^string_of_int n,`:riscvstate`) in
  let ev n = mk_comb(`read events`,s n) in
  let norm = RV32_REJ_NORM_CONV in
  let arithmetic = [RV32_REJ_XOF_NEXT;ARITH_RULE `SUC 0=1 /\ SUC 1=2 /\ SUC 2=3 /\ SUC(3+n)=3+(n+1) /\ (3+n)+1=3+(n+1)`] in
  let sampled = SPECL([ev(env+1)] @ all rv32_rej_out @ [sp] @
     (if initial then [] else [`\j. rv32_rej_samples ((inp:num->byte list) j) n`]) @ [field;pc])
        (if initial then RV32_REJ_X4_INITIAL else RV32_REJ_X4_REFILL) in
  let dispatch = SPECL([ev(env+2);cc;pc] @ (if initial then [sp;rv32_rej_out 0;rv32_rej_out 1] else []))
    (if initial then RV32_REJ_X4_INITIAL_DISPATCH else RV32_REJ_X4_REFILL_DISPATCH) in
  let finish_call body n rule =
    MP_TAC(CONV_RULE norm (BETA_RULE rule)) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[APPEND;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;RV32_REJ_SAMPLE_COUNT] THEN
       REPEAT CONJ_TAC THEN FIRST [ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ASM_REWRITE_TAC(body @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN RISCV_BIGSTEP_TAC RV32_REJ_X4_EXEC ("s"^string_of_int n) in
  prove(stmt,
    X_CHOOSE_THEN (mk_var("sq",type_of(fst(dest_exists(concl sq))))) (LABEL_TAC "squeeze") sq THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;APPEND;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    MAP_EVERY(fun j -> ASSUME_TAC(SPECL[rv32_rej_seed j;n] RV32_REJ_SAMPLE_COUNT)) (0--3) THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC RV32_REJ_X4_EXEC (1--(env-1)) THEN
    RV32_JALR_STEP_TAC RV32_REJ_X4_EXEC `word(pc+mlkem_shake128x4_squeezeblocks):int32` env THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (s env) THEN
    USE_THEN "squeeze" (fun th->finish_call arithmetic (env+1)
     (SPECL([ev env;rv32_rej_at sp 32] @ rv32_rej_slots sp @ [state;pc;`mc:num`;`mf:num`;`mr:num`;sp;
             rv32_rej_pc(if initial then 0xaf2c else 0xb1b8)]) th)) THEN
    FIRST_ASSUM(fun th->if is_eq(concl th) && is_var(lhs(concl th)) &&
         type_of(lhs(concl th))=`:(32 address_uarch_event)list` then SUBST_ALL_TAC th else failwith "squeeze trace") THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN
    MAP_EVERY(fun j->
      let th = SPECL([el j (rv32_rej_slots sp);rv32_rej_seed j] @ (if initial then [] else [n]) @ [s(env+1)])
                      (if initial then RV32_REJ_INITIAL_FIELDS else RV32_REJ_REFILL_FIELDS) in
      MP_TAC(CONV_RULE norm (REWRITE_RULE arithmetic th)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) (0--3) THEN
    MAP_EVERY(fun j->SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:(12 word)list->num`,rhs(concl(BETA_CONV(mk_comb(field,mk_small_numeral j))))),
      mk_small_numeral(if initial then 336 else 112))) ASSUME_TAC THENL
      [REWRITE_TAC[rv32_rej_stream_fields;rv32_rej_refill_fields;LENGTH_WORDLIST_OF_NUM;ARITH];ALL_TAC]) (0--3) THEN
    finish_call [] (env+2) sampled THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM rv32_rej_samples;GSYM RV32_REJ_SAMPLES_APPEND]) THEN
    finish_call [] (env+3) dispatch THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [DISCH_TAC THEN FIRST_ASSUM(fun th->MAP_EVERY ASSUME_TAC (CONJUNCTS(MP th (ASSUME(rv32_rej_round_more next))))) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
         (lhs(hd(conjuncts b))))) THEN REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN
      CONJ_TAC THENL [UNIFY_REFL_TAC;RV32_REJ_ROUND_BASE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      RV32_REJ_ROUND_BASE_TAC THEN MONOTONE_MAYCHANGE_TAC]);;

let RV32_REJ_X4_INITIAL_ROUND = assuming_proofs (fun () -> rv32_rej_round_rule true);;
let RV32_REJ_X4_REFILL_ROUND = assuming_proofs (fun () -> rv32_rej_round_rule false);;
