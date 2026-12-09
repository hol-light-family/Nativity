(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_sampling_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_entry_spec.ml";;

let RV32_REJ_RELEASE4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake128x4_release";;

let RV32_REJ_XOF_ZERO_STMT =
 `!b. rv32_rej_xof_state b 0=keccak_absorb_once_state 168 31 34 (num_of_bytelist b)`;;

let RV32_REJ_XOF_ZERO = assume_spec RV32_REJ_XOF_ZERO_STMT;;

let rv32_rej_abi_rule adjustment =
  let depth=3328+adjustment and lo=`lo:int32` and pc=`pc:num` and all=rv32_rej_four in
  let stack off=rv32_rej_at lo off in
  let local=stack 384 and d=all rv32_rej_out in
  let src j=rv32_rej_at `seed:int32` (64*j) in
  let inputs=mk_list(all(fun j->mk_pair(src j,`34`)),`:int32#num`) in
  let ws=mk_list(map(fun r->mk_pair(r,`512`)) d @ [mk_pair(lo,mk_small_numeral depth)],`:int32#num`) in
  let mem=mk_list(map(fun r->vsubst[r,`z:int32#num`] `memory :> bytes(z:int32#num)`) (dest_list ws),
                  type_of `memory :> bytes(z:int32#num)`) in
  let at=vsubst[inputs,`inputs:(int32#num)list`;ws,`ws:(int32#num)list`;mem,`ms:((riscvstate,num)component)list`] in
  let req=list_mk_conj([at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 (lo:int32) /\
      aligned 4 (ra:int32) /\ aligned 4 (mf:int32) /\ PAIRWISE nonoverlapping (ws:(int32#num)list) /\
      ALLPAIRS nonoverlapping ws (APPEND inputs [word pc,libmlkem_size;ea,el])`] @
      all(fun j->vsubst[rv32_rej_out j,`p:int32`;rv32_rej_seed j,`b:byte list`]
              `aligned 2 (p:int32) /\ LENGTH(b:byte list)=34 /\ mlkem_samplentt_terminates b`)) in
  let args=mk_list(d @ [`seed:int32`],`:int32`) in
  let pred l=mk_abs(`s:riscvstate`,list_mk_conj l) in
  let pre=pred([`ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc (val(mf:int32)) mr)`;
      rv32_rej_reg `PC` (rv32_rej_pc(layout "mlkem_poly_rej_uniform_x4"));rv32_rej_reg `SP` (stack depth);
      `read RA s=ra`;vsubst[args,`args:int32 list`] `C_ARGUMENTS args s`;`read(memory :> bytes(ea,el)) s=ev`;`read events s=e`] @
      all(fun j->vsubst[src j,`p:int32`;rv32_rej_seed j,`b:byte list`] `read(memory :> bytes(p:int32,34)) s=num_of_bytelist b`)) in
  let public=d @ [`seed:int32`;`inp:num->byte list`;pc;lo;`ra:int32`] in
  let f=mk_var("f",itlist mk_fun_ty(map type_of public) `:(32 address_uarch_event)list`) in
  let output j=vsubst[rv32_rej_out j,`p:int32`;rv32_rej_seed j,`b:byte list`]
    `!i. i<256 ==> ival(read(memory :> bytes16(word_add p (word(2*i)))) s)=mlkem_sample_ntt b i` in
  let post=pred([`read PC s=ra`] @ all output @
     [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`] (at
       `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
               (APPEND inputs (APPEND ws [word(pc+got_memset),4;ea,el;word(pc+rodata_mlk_KeccakF_RoundConstants),192])) ws`)]) in
  let stmt=list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],mk_imp(`memset_full_contract mf ea el ev`,
     mk_exists(f,list_mk_forall([`e:(32 address_uarch_event)list`] @ public @ [`mc:num`;`mr:num`],
       mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;at
         `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (ms:((riscvstate,num)component)list)`]))))) in
  let exec=RV32_REJ_X4_EXEC and rel=RV32_REJ_RELEASE4_EXEC in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let ev n=mk_comb(`read events`,st n) in
  let norm=RV32_REJ_NORM_CONV in
  let fix=WORD_RULE `word_sub (word_add lo (word 384)) (word 336):int32=word_add lo (word 48) /\
                     word_sub (word_add lo (word 384)) (word 48):int32=word_add lo (word 336)` in
  let call label args n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    USE_THEN label (MP_TAC o CONV_RULE norm o REWRITE_RULE[fix;RV32_REJ_XOF_ZERO] o BETA_RULE o SPECL(ev(n-1)::args)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let clear exe reg size n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET th))) THEN
    USE_THEN "clear" (MP_TAC o SPECL[ev(n-1);pc;reg;`word 0:int32`;mk_comb(`word:num->int32`,mk_small_numeral size);
                  mk_comb(`read RA`,st(n-1))]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC(LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC exe ("s"^string_of_int n) THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] in
  let mask=vsubst[stack (384+adjustment),`p:int32`;local,`q:int32`] `word_and p (word 4294967264):int32=q` in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
    witness "clear" (MATCH_MP(SPEC_ALL MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext) THEN
    witness "absorb" (MATCH_MP(SPEC_ALL RV32_REJ_X4_ABSORB34) ext)) THEN
    witness "sample" RV32_REJ_X4_SAMPLING THEN W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;APPEND;ALLPAIRS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN SUBGOAL_THEN mask ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 32 (lo:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN W(fun (_,w)->ACCEPT_TAC(BITBLAST_RULE w));ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j)
       (parse_term("S"^string_of_int j))) (0--11) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--24) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_init):int32` 25 THEN
    RV32_JALR_STEP_TAC RV32_REJ_X4_INIT_EXEC `word(pc+0xaee4):int32` 26 THEN
    RV32_IMAGE_STEPS_TAC exec (27--33) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_absorb_once):int32` 34 THEN
    call "absorb" ([stack 416] @ all src @ [`\j. num_of_bytelist ((inp:num->byte list) j)`;pc;`mc:num`;`mr:num`;
                                           local;rv32_rej_pc 0xaf04]) 35 THEN
    call "sample" (d @ [local;`inp:num->byte list`;pc;`mc:num`;`val(mf:int32)`;`mr:num`]) 36 THEN
    RV32_IMAGE_STEPS_TAC exec (37--38) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake128x4_release):int32` 39 THEN
    RV32_IMAGE_STEPS_TAC rel (40--46) THEN RV32_JALR_STEP_TAC rel `word(pc+plt_memset):int32` 47 THEN
    clear rel (stack 416) 800 48 THEN RV32_IMAGE_STEPS_TAC rel (49--51) THEN
    RV32_JALR_STEP_TAC rel `word(pc+0xb3fc):int32` 52 THEN
    RV32_IMAGE_STEPS_TAC exec (53--58) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 59 THEN
    clear exec (stack 1216) 2048 60 THEN RV32_IMAGE_STEPS_TAC exec (61--76) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
          (lhs(hd(conjuncts b))))) THEN REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_REJ_X4_ABI_ALIGNED = assuming_proofs (fun () -> rv32_rej_abi_rule 0);;
let RV32_REJ_X4_ABI_REALIGNED = assuming_proofs (fun () -> rv32_rej_abi_rule 16);;
