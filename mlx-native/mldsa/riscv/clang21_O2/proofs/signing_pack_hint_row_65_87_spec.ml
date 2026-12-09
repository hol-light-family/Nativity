(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_row_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_probe_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_count_65_87_spec.ml";;

let rv32_mldsa_wide_hint_row = new_definition
 `rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h i s <=>
   let pos=256*row+i in
   if mld_hint_count h pos<=omega then
     aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
     read PC s=word(if i=256 then pc+endpc else pc+head) /\ read A0 s=word i /\
     read A1 s=word_add a (word(4*i)) /\ read A2 s=word_add b (word(4*i)) /\
     read S3 s=d /\ read S5 s=word(mld_hint_count h pos) /\
     read S7 s=word 256 /\ read S8 s=word omega /\ read S9 s=word 261888 /\
     read S10 s=word 4294705408 /\ read S11 s=word 523776 /\
     (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j) /\
     (!j. j<256 ==> read(memory :> bytes32(word_add b (word(4*j)))) s=y j) /\
     (!t. t<omega ==> read(memory :> bytes8(word_add d (word t))) s=mld_hint_index h pos t)
   else read PC s=word(pc+failure)`;;

let MLDSA_SIGN_WIDE_HINT_NEXT_FITS_STMT =
 `!omega h p. mld_hint_count h (SUC p)<=omega <=> mld_hint_count h p<=omega /\ ~(h p /\ mld_hint_count h p=omega)`;;

let MLDSA_SIGN_WIDE_HINT_NEXT_FITS = assume_spec MLDSA_SIGN_WIDE_HINT_NEXT_FITS_STMT;;

let mldsa_sign_wide_hint_step name cap head endpc failure probe count next =
  let n=mk_small_numeral and omega=mk_small_numeral cap in
  let wide_fits=SPEC omega MLDSA_SIGN_WIDE_HINT_NEXT_FITS in
  let exec=MLDSA_SIGNING_EXEC name (head,head+4) in
  let at=vsubst[omega,`omega:num`;n head,`head:num`;n endpc,`endpc:num`;n failure,`failure:num`;
    `[PC;A0;A1;A2;A3;A4;S5]`,`regs:((riscvstate,int32)component)list`] in
  let byte=prove(`i<256 ==> (256*row+i) MOD 256=i`,SIMP_TAC[MOD_MULT_ADD;MOD_LT]) in
  let atpos=vsubst[`256*row+i`,`pos:num`;omega,`omega:num`] in
  let cnt=atpos `mld_hint_count h pos` in
  let a=`word_add a (word(4*i)):int32` and b=`word_add b (word(4*i)):int32` in
  let choose label th args=MP_TAC(SPECL args th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN(mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let invoke label k=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
    REMOVE_THEN label (MP_TAC o SPEC (vsubst[s,`s:riscvstate`] `read events s`)) THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) THEN TRY(ASM_SIMP_TAC[ARITH] THEN NO_TAC) in
  let arith=[ADD_CLAUSES;ARITH_RULE `i<256 ==> ~(i=256)`;GSYM ADD_ASSOC;ARITH_RULE `n+SUC i=SUC(n+i)`] in
  let facts=REWRITE_RULE[LET_DEF;LET_END_DEF] (INST[omega,`omega:num`;n head,`head:num`;
    n endpc,`endpc:num`;n failure,`failure:num`] (SPEC_ALL rv32_mldsa_wide_hint_row)) in
  let norm=[ARITH_RULE `4*SUC i=4*i+4`;WORD_RULE `word_add (word_add a (word(4*i))) (word 4):int32=word_add a (word(4*i+4))`] in
  let prefix=map (REWRITE_RULE[GSYM ADD1]) [MLD_HINT_COUNT_ADD1;MLD_HINT_INDEX_ADD1] in
  prove(at `!row pc a b d x y h i. aligned 4 a /\ aligned 4 b /\ i<256 /\
     ALL (nonoverlapping (d,omega)) [a,1024;b,1024;word pc,libmldsa_size] /\
     (h(256*row+i) <=> mld_make_hint_32 (x i) (y i)) ==>
     ?delta. !e. ensures riscv
       (\s. rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h i s /\ read events s=e)
       (\s. rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h (SUC i) s /\ read events s=APPEND delta e /\
            memaccess_inbounds delta [a,1024;b,1024;d,omega] [d,omega])
       (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,omega)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC(ALL::NONOVERLAPPING_CLAUSES::arith) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*i)):int32) /\ aligned 4 (word_add b (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
       CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    let cntle=mk_binop `(<=):num->num->bool` cnt omega in
    let hit=`mld_make_hint_32 ((x:num->int32) i) (y i)` in
    let overflow=mk_eq(cnt,omega) in
    ASM_CASES_TAC cntle THENL
     [choose "probe" probe [`pc:num`;a;b;`(x:num->int32) i`;`(y:num->int32) i`] THEN
      choose "count" count [`pc:num`;`d:int32`;`i:num`;cnt] THEN
      choose "next" next [`pc:num`;a;b;`i:num`] THEN
      EXISTS_TAC(vsubst[cnt,`numh:num`;omega,`omega:num`] `if mld_make_hint_32 ((x:num->int32) i) (y i) then
         if (numh:num)=omega then APPEND count probe else APPEND next (APPEND count probe) else APPEND next probe :(32 address_uarch_event)list`) THEN
      ASM_CASES_TAC hit THENL [ASM_CASES_TAC overflow;ALL_TAC] THEN
      TRY(SUBGOAL_THEN (mk_binop `(<):num->num->bool` cnt omega) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN ASM_SIMP_TAC(facts::ARITH::arith) THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN(atpos `!t. t<omega /\ ~(t=mld_hint_count h pos) ==> read(memory :> bytes8(word_add d (word t))) s0=mld_hint_index h pos t`)
        ASSUME_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      invoke "probe" 1 THEN
      W(fun (asl,_)->if exists(fun (_,th)->concl th=hit) asl then invoke "count" 2 THEN
        (if exists(fun (_,th)->concl th=overflow) asl then ALL_TAC else invoke "next" 3) else invoke "next" 2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(wide_fits::arith) THEN
      ASM_REWRITE_TAC(prefix @ arith @ norm @ [ADD1;APPEND_ASSOC;ADD_CLAUSES;LE_REFL;ARITH]) THEN REPEAT CONJ_TAC THEN
      W(fun (_,w)->if is_const(fst(strip_comb w)) && name_of(fst(strip_comb w))="memaccess_inbounds" then
        REWRITE_TAC[GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC else ALL_TAC) THEN
      TRY(X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_CASES_TAC (mk_eq(`t:num`,cnt)) THEN
          ASM_SIMP_TAC[byte;MOD_LT] THEN NO_TAC) THEN
      TRY ASM_ARITH_TAC;
      EXISTS_TAC `[]:(32 address_uarch_event)list` THEN GEN_TAC THEN
      ASM_REWRITE_TAC(facts::wide_fits::APPEND::memaccess_inbounds_def::ALL::arith) THEN
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

let mldsa_sign_wide_hint_scan cap head endpc failure full =
  let n=mk_small_numeral in
  let param=vsubst[n cap,`omega:num`;n head,`head:num`;n endpc,`endpc:num`;n failure,`failure:num`] in
  let _,imp=strip_forall(concl full) in
  let _,post=dest_exists(rand imp) in
  let frame=rand(snd(dest_forall post)) in
  (* Abstract the frame's destination before substituting it under the
     destination binder of the complete-row statement. *)
  let stmt=vsubst[mk_abs(`d:int32`,frame),`effect:int32->riscvstate->riscvstate->bool`]
   (param
    `!row pc a b d x y h. aligned 4 a /\ aligned 4 b /\ ALL (nonoverlapping (d,omega)) [a,1024;b,1024;word pc,libmldsa_size] /\
       (!i. i<256 ==> (h(256*row+i) <=> mld_make_hint_32 (x i) (y i))) ==>
       ?delta. !e. ensures riscv
         (\s. rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h 0 s /\ read events s=e)
         (\s. rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h 256 s /\ read events s=APPEND delta e /\
              memaccess_inbounds delta [a,1024;b,1024;d,omega] [d,omega]) (effect d)`) in
  let inv=param `rv32_mldsa_wide_hint_row omega head endpc failure row pc a b d x y h` in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL[inv;frame;param `[a:int32,1024;b,1024;d,omega]`;param `[d:int32,(omega:num)]`] MLDSA_SIGN_HINT_CHAIN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [SUBSUMED_MAYCHANGE_TAC;MAYCHANGE_IDEMPOT_TAC;
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC full THEN ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `256`) THEN REWRITE_TAC[LE_REFL]]);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_ROW_STEP  = assuming_proofs (fun () ->
  mldsa_sign_wide_hint_step "sign_hint_step_65" 55 0xc350 0xc304 0xc388
    MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_HINT_PROBE MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_COUNT
    MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_NEXT);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_ROW_SCAN  = assuming_proofs (fun () ->
  mldsa_sign_wide_hint_scan 55 0xc350 0xc304 0xc388 MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_ROW_STEP);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_ROW_STEP  = assuming_proofs (fun () ->
  mldsa_sign_wide_hint_step "sign_hint_step_87" 75 0x10788 0x1073c 0x107c0
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_HINT_PROBE MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_COUNT
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_NEXT);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_ROW_SCAN  = assuming_proofs (fun () ->
  mldsa_sign_wide_hint_scan 75 0x10788 0x1073c 0x107c0 MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_ROW_STEP);;
