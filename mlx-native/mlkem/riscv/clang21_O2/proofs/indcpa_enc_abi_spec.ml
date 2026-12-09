(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_body_spec.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

(* Use the bottom of the actual frame as the induction-free ABI coordinate.
   The sixteen-byte realignment changes only the caller's saved-word offsets. *)
let rv32_indcpa_enc_abi_rule ?(functional=false) k extra full body =
  let depth=el(k-2)[11648;16832;22400]+extra and deep=el(k-2)[3328;3648;3328] in
  let num=mk_small_numeral and lo=`lo:int32` and sp=`sp:int32` in
  let ptr n=vsubst[num n,`n:num`] `word_add lo (word n):int32` in
  let qs,b=strip_forall full in let lib,ex=dest_imp b in let f,all=dest_exists ex in
  let args,imp=strip_forall(rhs(concl(DEPTH_CONV let_CONV all))) in
  let cond=`aligned 32 (sp:int32)` in
  let imp=rhs(concl(REWRITE_CONV[COND_CLAUSES](subst[(if extra=0 then `T` else `F`),cond] imp))) in
  let fc=find_term(fun tm->let h,a=strip_comb tm in h=f && length a=7+1) imp in
  let goal=subst[mk_comb(`aligned 32:int32->bool`,lo),`aligned 16 (sp:int32)`;
        lo,vsubst[num depth,`d:num`] `word_sub sp (word d):int32`;vsubst[lo,sp] fc,fc;ptr depth,sp] imp in
  let stmt=list_mk_forall(qs,mk_imp(lib,mk_exists(f,list_mk_forall(map (fun v->if v=sp then lo else v) args,goal)))) in
  let subcanon=WORD_RULE `word_sub (word_add lo a) b:int32=word_add lo (word_sub a b)` in
  let norm=REWRITE_CONV[subcanon;WORD_RULE `word_sub x x:int32=word 0`;WORD_ADD_0] THENC RV32_KEYPAIR_LOCAL_NORM in
  let local=ptr deep and exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_indcpa_enc") in
  let maskgoal=vsubst[ptr(deep+extra),`p:int32`;local,`q:int32`] `word_and p (word 4294967264):int32=q` in
  let inputs=[`ct:int32`;`msg:int32`;`pk:int32`;`coins:int32`;`rho:byte list`;`pc:num`;lo;`ra:int32`] in
  let saves=map(fun j->mk_pair(ptr(depth-4*j),num 4)) (rev(1--13)) in
  let access name=map(fun p->mk_comb(mk_mconst(name,`:int32#num->32 address_uarch_event`),p)) saves in
  let ret=vsubst[num(el(k-2)[0x9240;0xc568;0x3f24]),`n:num`] `EventJump(word(pc+n):int32,ra,T)` in
  if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "Open encryption ABI statement";
  prove((if functional then dec_correct_stmt stmt else stmt),MAP_EVERY X_GEN_TAC qs THEN DISCH_THEN(fun ext->
      let th=MP(SPECL qs body) ext in if functional then LABEL_TAC "body" th else
      let g=mk_var("body",type_of(fst(dest_exists(concl th)))) in
      X_CHOOSE_THEN g (LABEL_TAC "body") th THEN
      let mid=list_mk_comb(g,local::butlast(butlast inputs)) in
      let seq=mk_binop `APPEND:(32 address_uarch_event)list->(32 address_uarch_event)list->(32 address_uarch_event)list` in
      EXISTS_TAC(list_mk_abs(inputs,seq(mk_list(ret::access "EventLoad",type_of ret))
        (seq mid (mk_list(access "EventStore",type_of ret)))))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN maskgoal ASSUME_TAC THENL [UNDISCH_TAC `aligned 32 (lo:int32)` THEN REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN
       W(fun (_,w)->ACCEPT_TAC(BITBLAST_RULE w));ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (parse_term("S"^string_of_int j))) (0--11) THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--19) THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s19:riscvstate` THEN
    USE_THEN "body" (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC `s19:riscvstate` [local;`ct:int32`;`msg:int32`;`pk:int32`;`coins:int32`;
        `ek:byte list`;`m:byte list`;`r:byte list`;`pc:num`;`mr:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;GSYM(ARITH_RULE `2 EXP 32=4294967296`)] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec "s20" THEN RV32_IMAGE_STEPS_TAC exec (21--36) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
      FIRST_ASSUM(fun eq->if is_var(lhs(concl eq)) && fst(dest_var(lhs(concl eq)))="es"
                          then RULE_ASSUM_TAC(REWRITE_RULE[eq]) else failwith "events") THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_ABI_PROOF () = map2(fun (k,stmt) body->map(fun extra->rv32_indcpa_enc_abi_rule k extra stmt body) [0;16])
  [2,MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;
   3,MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;
   4,MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT] RV32_INDCPA_ENC_BODY;;

let RV32_INDCPA_ENC_ABI = assuming_proofs RV32_INDCPA_ENC_ABI_PROOF;;
