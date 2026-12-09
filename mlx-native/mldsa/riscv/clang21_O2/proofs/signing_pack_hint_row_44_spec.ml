(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_probe_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_count_44_spec.ml";;

needs "mldsa/riscv/lib/signing_hint_chain.ml";;

let rv32_mldsa44_hint_regs = new_definition
 `rv32_mldsa44_hint_regs row =
   if row=0 then (A5,A6,A1,A2,A3,A4,0x6a9c,0x6ad4)
   else if row=1 then (A1,A6,A2,A3,A4,A5,0x6b30,0x6b58)
   else if row=2 then (A5,A6,A1,A2,A3,A4,0x6ba4,0x6bdc)
   else (A1,S0,A2,A3,A4,A5,0x6c24,0x6c8c)`;;

let rv32_mldsa44_hint_row = new_definition
 `rv32_mldsa44_hint_row row pc a b d x y h i s <=>
   let lo,hi,bound,neg,twice,lim,head,endpc = rv32_mldsa44_hint_regs row in
   let pos=256*row+i in
   if mld_hint_count h pos<=80 then
     aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
     read PC s=word(if i=256 then pc+endpc else pc+head) /\ read A0 s=word i /\
     read lo s=word_add a (word(4*i)) /\ read hi s=word_add b (word(4*i)) /\
     read S1 s=d /\ read S5 s=word 95232 /\ read S6 s=word(mld_hint_count h pos) /\
     read bound s=word 256 /\ read neg s=word 4294872064 /\ read twice s=word 190464 /\ read lim s=word 80 /\
     (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j) /\
     (!j. j<256 ==> read(memory :> bytes32(word_add b (word(4*j)))) s=y j) /\
     (!t. t<80 ==> read(memory :> bytes8(word_add d (word t))) s=mld_hint_index h pos t)
   else read PC s=word(pc+0x6c5c)`;;

let MLDSA_SIGN_HINT_NEXT_FITS_STMT =
 `!h p. mld_hint_count h (SUC p)<=80 <=> mld_hint_count h p<=80 /\ ~(h p /\ mld_hint_count h p=80)`;;

let MLDSA_SIGN_HINT_NEXT_FITS = assume_spec MLDSA_SIGN_HINT_NEXT_FITS_STMT;;

let mldsa_sign44_hint_row_step row =
  let n=mk_small_numeral in
  let lo,hi,head=el row [`A5`,`A6`,0x6a9c;`A1`,`A6`,0x6b30;`A5`,`A6`,0x6ba4;`A1`,`S0`,0x6c24] in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_head_"^string_of_int row) (head,head+4) in
  let regs=setify [`PC`;`A0`;`A7`;(if row=3 then `A6` else `T0`);`S6`;lo;hi] in
  let at=vsubst[n row,`row:num`;mk_list(regs, type_of `PC`),`regs:((riscvstate,int32)component)list`] in
  let pos=rhs(concl((NUM_REDUCE_CONV THENC REWRITE_CONV[ADD_CLAUSES])(at `256*row+i`))) in
  let byte=REWRITE_RULE[ADD_CLAUSES] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (prove(at `i<256 ==> (256*row+i) MOD 256=i`,SIMP_TAC[MOD_MULT_ADD;MOD_LT]))) in
  let atpos=vsubst[pos,`pos:num`] in
  let cnt=atpos `mld_hint_count h pos` in
  let a=`word_add a (word(4*i)):int32` and b=`word_add b (word(4*i)):int32` in
  let choose label th args=MP_TAC(SPECL args th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN(mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let invoke label k=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
    REMOVE_THEN label (MP_TAC o SPEC (vsubst[s,`s:riscvstate`] `read events s`)) THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) THEN TRY(ASM_SIMP_TAC[ARITH] THEN NO_TAC) in
  let arith=[ARITH_RULE(at `256*row=ofs` |> vsubst[n(256*row),`ofs:num`]);ADD_CLAUSES;
    ARITH_RULE `i<256 ==> ~(i=256)`;GSYM ADD_ASSOC;ARITH_RULE `n+SUC i=SUC(n+i)`] in
  let facts=REWRITE_RULE [rv32_mldsa44_hint_regs;ARITH;LET_DEF;LET_END_DEF]
    (INST[n row,`row:num`] (SPEC_ALL rv32_mldsa44_hint_row)) in
  let norm=[ARITH_RULE `4*SUC i=4*i+4`;WORD_RULE `word_add (word_add a (word(4*i))) (word 4):int32=word_add a (word(4*i+4))`] in
  let prefix=map (REWRITE_RULE[GSYM ADD1]) [MLD_HINT_COUNT_ADD1;MLD_HINT_INDEX_ADD1] in
  prove(at `!pc a b d x y h i. aligned 4 a /\ aligned 4 b /\ i<256 /\
     ALL (nonoverlapping (d,80)) [a,1024;b,1024;word pc,libmldsa_size] /\
     (h(256*row+i) <=> mld_make_hint_88 (x i) (y i)) ==>
     ?delta. !e. ensures riscv
       (\s. rv32_mldsa44_hint_row row pc a b d x y h i s /\ read events s=e)
       (\s. rv32_mldsa44_hint_row row pc a b d x y h (SUC i) s /\ read events s=APPEND delta e /\
            memaccess_inbounds delta [a,1024;b,1024;d,80] [d,80])
       (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,80)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC(ALL::NONOVERLAPPING_CLAUSES::arith) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*i)):int32) /\ aligned 4 (word_add b (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    let cntle=mk_binop `(<=):num->num->bool` cnt `80` in
    let hit=`mld_make_hint_88 ((x:num->int32) i) (y i)` in
    let overflow=mk_eq(cnt,`80`) in
    ASM_CASES_TAC cntle THENL
     [choose "probe" (el row MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_HINT_PROBE) [`pc:num`;a;b;`(x:num->int32) i`;`(y:num->int32) i`] THEN
      choose "count" (el row MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_COUNT) [`pc:num`;`d:int32`;`i:num`;cnt] THEN
      choose "next" (el row MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_NEXT) [`pc:num`;a;b;`i:num`] THEN
      EXISTS_TAC(vsubst[cnt,`numh:num`] `if mld_make_hint_88 ((x:num->int32) i) (y i) then
         if numh=80 then APPEND count probe else APPEND next (APPEND count probe) else APPEND next probe :(32 address_uarch_event)list`) THEN
      ASM_CASES_TAC hit THENL [ASM_CASES_TAC overflow;ALL_TAC] THEN
      TRY(SUBGOAL_THEN (mk_binop `(<):num->num->bool` cnt `80`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN ASM_SIMP_TAC(facts::ARITH::arith) THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN(atpos `!t. t<80 /\ ~(t=mld_hint_count h pos) ==> read(memory :> bytes8(word_add d (word t))) s0=mld_hint_index h pos t`)
        ASSUME_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      invoke "probe" 1 THEN
      W(fun (asl,_)->if exists(fun (_,th)->concl th=hit) asl then invoke "count" 2 THEN
        (if exists(fun (_,th)->concl th=overflow) asl then ALL_TAC else invoke "next" 3) else invoke "next" 2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(MLDSA_SIGN_HINT_NEXT_FITS::arith) THEN
      ASM_REWRITE_TAC(prefix @ arith @ norm @ [ADD1;APPEND_ASSOC;ADD_CLAUSES;LE_REFL;ARITH]) THEN REPEAT CONJ_TAC THEN
      W(fun (_,w)->if is_const(fst(strip_comb w)) && name_of(fst(strip_comb w))="memaccess_inbounds" then
        REWRITE_TAC[GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC else ALL_TAC) THEN
      TRY(X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_CASES_TAC (mk_eq(`t:num`,cnt)) THEN
          ASM_SIMP_TAC[byte;MOD_LT] THEN NO_TAC) THEN
      TRY ASM_ARITH_TAC;
      EXISTS_TAC `[]:(32 address_uarch_event)list` THEN GEN_TAC THEN
      ASM_REWRITE_TAC(facts::MLDSA_SIGN_HINT_NEXT_FITS::APPEND::memaccess_inbounds_def::ALL::arith) THEN
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_STEP  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_row_step (0--3));;

let mldsa_sign44_hint_row_scan row =
  let full=el row MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_STEP in
  let _,imp=strip_forall(concl full) in
  let _,post=dest_exists(rand imp) in
  let frame=rand(snd(dest_forall post)) in
  let at=vsubst[mk_small_numeral row,`row:num`;frame,`frame:riscvstate->riscvstate->bool`] in
  (* Abstract the frame's destination before substituting it under the
     destination binder of the complete-row statement. *)
  let stmt=vsubst[mk_abs(`d:int32`,frame),`effect:int32->riscvstate->riscvstate->bool`]
   (vsubst[mk_small_numeral row,`row:num`]
    `!pc a b d x y h. aligned 4 a /\ aligned 4 b /\ ALL (nonoverlapping (d,80)) [a,1024;b,1024;word pc,libmldsa_size] /\
       (!i. i<256 ==> (h(256*row+i) <=> mld_make_hint_88 (x i) (y i))) ==>
       ?delta. !e. ensures riscv
         (\s. rv32_mldsa44_hint_row row pc a b d x y h 0 s /\ read events s=e)
         (\s. rv32_mldsa44_hint_row row pc a b d x y h 256 s /\ read events s=APPEND delta e /\
              memaccess_inbounds delta [a,1024;b,1024;d,80] [d,80]) (effect d)`) in
  let inv=at `rv32_mldsa44_hint_row row pc a b d x y h` in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL[inv;frame;`[a:int32,1024;b,1024;d,80]`;`[d:int32,80]`] MLDSA_SIGN_HINT_CHAIN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SUBSUMED_MAYCHANGE_TAC;MAYCHANGE_IDEMPOT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC full THEN ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `256`) THEN REWRITE_TAC[LE_REFL]]);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_SCAN  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_row_scan (0--3));;
