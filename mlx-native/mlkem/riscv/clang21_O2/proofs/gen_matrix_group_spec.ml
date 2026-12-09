(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_input_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_tags_spec.ml";;

let RV32_GEN_MATRIX_GROUP_RULE k g transposed =
  let tagth=el (if transposed then 1 else 0) (el g
     (if k=3 then RV32_GEN_MATRIX_TAGS_K3 else RV32_GEN_MATRIX_TAGS_K4)) in
  let first,next=el g (if k=3 then [0xb9f4,0xba4c;0xba4c,0xbab0] else
    [0x2d9c,0x2df4;0x2df4,0x2e58;0x2e58,0x2ed4;0x2ed4,0x2f50]) in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_gen_matrix") in
  let num=mk_small_numeral and sp=`sp:int32` and a=`a:int32` and state=`s:riscvstate` in
  let addr p i=if i=0 then p else vsubst[p,`p:int32`;num i,`i:num`] `word_add p (word i):int32` in
  let dest j=addr a (512*(4*g+j)) and source j=addr sp (64*j) in
  let coords j=let x=4*g+j in if transposed then x/k,x mod k else x mod k,x/k in
  let seed j=let lo,hi=coords j in vsubst[num lo,`lo:num`;num hi,`hi:num`] `APPEND (rho:byte list) [word lo;word hi]` in
  let pcs i=vsubst[num i,`off:num`] `word(pc+off):int32` in
  let pred cs=mk_abs(state,list_mk_conj cs) in
  let ws=mk_list([mk_pair(dest 0,`2048`);`word_sub sp (word 3328):int32,3328`] @
                  map(fun j->mk_pair(addr sp (64*j+32),`2`)) (0--3),`:int32#num`) in
  let ws_mem=mk_list(map(fun z->vsubst[z,`p:int32#num`] `memory :> bytes(p:int32#num)`) (dest_list ws),
                      type_of `memory :> bytes(p:int32#num)`) in
  let changed=if k=3 && g=1 then [`S2`] else if k=4 && g=3 then [`S1`] else [] in
  let frame=vsubst[mk_list(changed,type_of `SP`),`rs:((riscvstate,int32)component)list`;
                   ws_mem,`ms:((riscvstate,num)component)list`]
     `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (rs:((riscvstate,int32)component)list) ,,
      MAYCHANGE (ms:((riscvstate,num)component)list)` in
  let req=list_mk_conj([`aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\
     aligned 32 (sp:int32) /\ aligned 2 (a:int32) /\ aligned 4 (mf:int32) /\ LENGTH(rho:byte list)=32`;
     (if transposed then `~(v=word 0:int32)` else `v=word 0:int32`);
     vsubst[dest 0,`d:int32`] `PAIRWISE nonoverlapping [(d:int32),2048;word_sub sp (word 3328),3554] /\
          ALLPAIRS nonoverlapping [d,2048;word_sub sp (word 3328),3554] [word pc,libmlkem_size;ea,el]`] @
     map(fun j->mk_comb(`mlkem_samplentt_terminates`,seed j)) (0--3)) in
  let pre=pred([`ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc (val(mf:int32)) mr)`;
    mk_eq(`read PC s`,pcs first);`read SP s=sp`;`read S1 s=a`;`read S2 s=v`;
    `read(memory :> bytes(ea,el)) s=ev`;`read events s=e`] @
    map(fun j->vsubst[source j,`p:int32`] `read(memory :> bytes(p:int32,32)) s=num_of_bytelist rho`) (0--3)) in
  let post=pred([mk_eq(`read PC s`,pcs next)] @
    map(fun reg->mk_eq(list_mk_icomb "read" [reg;state],sp)) changed @
    map(fun j->vsubst[dest j,`d:int32`;seed j,`b:byte list`]
        `!i. i<256 ==> ival(read(memory :> bytes16(word_add d (word(2*i)))) s)=mlkem_sample_ntt b i`) (0--3) @
    [vsubst[mk_list([mk_pair(dest 0,`2048`);`word_sub sp (word 3328):int32,3328`;`sp:int32,226`],`:int32#num`),`ws:(int32#num)list`]
      `?es. read events s=APPEND es e /\ es=f (a:int32) (sp:int32) (rho:byte list) (pc:num) /\
           memaccess_inbounds es (APPEND ws [ea,el;word(pc+got_memset),4;
                                  word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`]) in
  let stmt=list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],mk_imp(`memset_full_contract mf ea el ev`,
    mk_exists(`f:int32->int32->byte list->num->(32 address_uarch_event)list`,
     list_mk_forall([`e:(32 address_uarch_event)list`;a;sp;`v:int32`;`rho:byte list`;`pc:num`;`mc:num`;`mr:num`],
       mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame]))))) in
  if frees stmt <> [] || type_vars_in_term stmt <> [] then failwith "Open matrix group statement";
  let norm=REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let lookup f=let xs=map f (0--3) in let ty=type_of(hd xs) in
    mk_abs(`j:num`,list_mk_icomb "EL" [`j:num`;mk_list(xs,ty)]) in
  let split=MESON[] `(!j i. j<4 /\ i<256 ==> P j i) <=> (!j. j<4 ==> !i. i<256 ==> P j i)` in
  prove(stmt, REPEAT GEN_TAC THEN DISCH_THEN(fun ext -> bind "rej"
     (MATCH_MP(SPEC_ALL MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext)) THEN
    bind "tags" tagth THEN W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_RANDOM_CALL_TAC exec "tags" [`read events s`;sp;a;`v:int32`;`pc:num`] 1 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    MAP_EVERY(fun j->let lo,hi=coords j in
      MP_TAC(CONV_RULE norm (SPECL[source j;`rho:byte list`;num hi;num lo;`s1:riscvstate`] RV32_GEN_MATRIX_INPUT)) THEN
      ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE] THEN DISCH_TAC) (0--3) THEN
    USE_THEN "rej" (MP_TAC o SPECL[`read events s1`;lookup dest;sp;lookup seed;`pc:num`;`mc:num`;`mr:num`;sp;pcs next]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;split;RV32_FORALL_FOUR;MAP;APPEND;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV THENC norm) THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH] THEN CONV_TAC norm THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32=4294967296`)] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check(fun th -> let l,r=dest_eq(concl th) in
      is_var l && type_of l = `:(32 address_uarch_event)list` && not(is_var r)))) THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,
        `e:(32 address_uarch_event)list`](lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_GROUPS_K3 = assuming_proofs (fun () -> map (fun g->map (RV32_GEN_MATRIX_GROUP_RULE 3 g) [false;true]) (0--1));;
let RV32_GEN_MATRIX_GROUPS_K4 = assuming_proofs (fun () -> map (fun g->map (RV32_GEN_MATRIX_GROUP_RULE 4 g) [false;true]) (0--3));;
