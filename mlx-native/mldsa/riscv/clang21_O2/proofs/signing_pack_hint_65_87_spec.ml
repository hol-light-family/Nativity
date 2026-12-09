(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_row_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_32_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform.ml";;

let mldsa_sign_wide_hint_encoding rows cap sigoff =
  let n=mk_small_numeral in
  let at=vsubst[n rows,`rows:num`;n cap,`cap:num`;n sigoff,`sigoff:num`;n(rows*256),`coeffs:num`;n(rows+cap),`hintbytes:num`] in
  let ends=map (fun j->vsubst[n(sigoff+cap+j),`off:num`;n(256*(j+1)),`pos:num`]
    `read(memory :> bytes8(word_add sig (word off))) (s:riscvstate)=word(mld_hint_count h pos)`) (0--(rows-1)) in
  let counts=list_mk_abs([`sig:int32`;`h:num->bool`;`s:riscvstate`],list_mk_conj ends) in
  let stmt=at(vsubst[counts,`counts:int32->(num->bool)->riscvstate->bool`]
    `!sig h s. (!t. t<cap ==> read(memory :> bytes8(word_add (word_add sig (word sigoff)) (word t))) s=mld_hint_index h coeffs t) /\
         counts sig h s ==> !t. t<hintbytes ==> read(memory :> bytes8(word_add (word_add sig (word sigoff)) (word t))) s=
                                mld_pack_hints cap rows h t`) in
  let values=list_mk_disj(map (fun t->mk_eq(`t:num`,n t)) (cap--(cap+rows-1))) in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_CASES_TAC(at `t<cap`) THEN
    ASM_SIMP_TAC[mld_pack_hints;ARITH] THEN SUBGOAL_THEN values MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let mldsa_sign_wide_pack_hint_stmt rows cap sigoff entry =
  let n=mk_small_numeral in
  vsubst[n cap,`cap:num`;n rows,`rows:num`;n(cap+rows),`hintbytes:num`;n sigoff,`sigoff:num`;n entry,`entry:num`;
         n(256*rows),`coeffs:num`;n(1024*rows),`lowbytes:num`;n(128*rows),`highbytes:num`]
 `!mf ea el ev. memset_full_contract mf ea el ev ==> !sig a b tmp x B pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 a /\ aligned 4 tmp /\
    aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
    PAIRWISE nonoverlapping [word_add sig (word sigoff),hintbytes;tmp,1024;word_sub stackpointer (word 64),64] /\
    ALLPAIRS nonoverlapping [word_add sig (word sigoff),hintbytes;tmp,1024;word_sub stackpointer (word 64),64]
                            [a,lowbytes;b,highbytes;word pc,libmldsa_size;ea,el] /\ reaches (mld_polyvec_make_hint_32 x B) ==>
    ?delta. !e cp rb. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
          read PC s=word(pc+entry) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [sig;a;b;tmp] s /\
          (!i. i<coeffs ==> read(memory :> bytes32(word_add a (word(4*i)))) s=x i) /\
          (!j. j<highbytes ==> read(memory :> bytes8(word_add b (word j))) s=B j) /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=ra /\ C_RETURN s=mld_pack_hints_ret cap rows (mld_polyvec_make_hint_32 x B) /\
          (mld_hint_count (mld_polyvec_make_hint_32 x B) coeffs<=cap ==>
            !j. j<hintbytes ==> read(memory :> bytes8(word_add (word_add sig (word sigoff)) (word j))) s=
                         mld_pack_hints cap rows (mld_polyvec_make_hint_32 x B) j) /\
          read events s=APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word sigoff),hintbytes;tmp,1024;word_sub stackpointer (word 64),64;
                                    a,lowbytes;b,highbytes;word(pc + got_memset),4;ea,el]
                                   [word_add sig (word sigoff),hintbytes;tmp,1024;word_sub stackpointer (word 64),64])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sig (word sigoff),hintbytes);memory :> bytes(tmp,1024);memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let mldsa_sign_wide_pack_hint_guard rows cap count =
  let h=`h:num->bool` in
  let bounds=map(fun j->let t=vsubst[mk_small_numeral(256*(j+1)),`endpos:num`;mk_small_numeral cap,`cap:num`] `mld_hint_count h endpos<=cap` in
    if j=count then mk_neg t else t) (0--(min (rows-1) count)) in mk_abs(h,list_mk_conj bounds);;

let mldsa_sign_wide_pack_hint_path k cap sigoff entry fillcall rowpc head endpc failure retend scanth count =
  let n=mk_small_numeral and rows=0--(min count (k-1)) in
  let at=vsubst[n cap,`cap:num`;n(cap+k),`hintbytes:num`;n sigoff,`sigoff:num`;n(128*k),`highbytes:num`] in
  let encoding=mldsa_sign_wide_hint_encoding k cap sigoff in
  let exec=MLDSA_SIGNING_EXEC ("sign_pack_hint_"^string_of_int k) (entry,retend) in
  let stmt=rhs(concl(DEPTH_CONV BETA_CONV (vsubst[mldsa_sign_wide_pack_hint_guard k cap count,`reaches:(num->bool)->bool`] (mldsa_sign_wide_pack_hint_stmt k cap sigoff entry)))) in
  let h=`mld_polyvec_make_hint_32 x B` and d=at `word_add sig (word sigoff):int32` in
  let add p k=if k=0 then p else vsubst[p,`p:int32`;n k,`k:num`] `word_add p (word k):int32` in
  let slice x k=if k=0 then x else mk_abs(`i:num`,mk_comb(x,vsubst[n k,`k:num`] `k+i`)) in
  let bx j=slice `B:num->byte` (128*j) and ax j=slice `x:num->int32` (256*j) in
  let packed j=mk_comb(`mld_polyw1_unpack_32`,bx j) in
  let coeff j=REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (SPECL [`128`;`mld_polyw1_unpack_32`;`B:num->byte`;n j] MLD_POLYVEC_UNPACK_COEFF)) in
  let imports=[`cp:num`;`val(mf:int32)`;`rb:num`] in
  let witness label th=X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let guard j=vsubst[n(256*(j+1)),`q:num`;n cap,`cap:num`] `mld_hint_count (mld_polyvec_make_hint_32 x B) q<=cap` in
  let jump va=RV32_JALR_STEP_TAC exec (vsubst[n va,`va:num`] `word(pc+va):int32`) in
  let scanlabel j="scan"^string_of_int j in
  let setup j=MP_TAC(SPECL [n j;`pc:num`;add `a:int32` (1024*j);`tmp:int32`;d;ax j;packed j;h] scanth) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC THEN NO_TAC;
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[mld_polyvec_make_hint_32] THEN
       CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_SIMP_TAC[coeff j;ADD_CLAUSES]];
      DISCH_THEN(witness(scanlabel j))] in
  let offss=map(fun k->SPEC (n k) (WORD_RULE `!k. word_add b (word(k+i)):int32=word_add (word_add b (word k)) (word i)`)) (map (fun j->128*j) (1--(k-1))) in
  let dec j k=MLDSA_SPONGE_CALL_TAC exec "decode" ([`read events s`;`tmp:int32`;add `b:int32` (128*j);bx j;`pc:num`;`read RA s`] @ imports) k in
  let facts j=REWRITE_RULE[LET_DEF;LET_END_DEF;ARITH] (INST[n j,`row:num`;n cap,`omega:num`;n head,`head:num`;
      n endpc,`endpc:num`;n failure,`failure:num`] (SPEC_ALL rv32_mldsa_wide_hint_row)) in
  (* The row invariant carries the code for induction. The caller already
     frames it across the scan and each subsequent store. *)
  let drop_code th=let op,args=strip_comb(concl th) in
    let post=el 2 args in let s,body=dest_abs post in
    let keep=filter (fun h->name_of(fst(strip_comb(concl h))) <> "aligned_bytes_loaded") (CONJUNCTS (ASSUME body)) in
    let result=end_itlist CONJ keep in let post2=mk_abs(s,concl result) in
    let imp=GEN s (DISCH body result) in
    let rule=ISPECL [el 1 args;el 3 args;post;post2] ENSURES_POSTCONDITION_THM in
    MATCH_MP (BETA_RULE (INST[hd args,mk_var("step",type_of(hd args))] rule)) (CONJ imp th) in
  let scan j k=let st=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
    REMOVE_THEN (scanlabel j) (MP_TAC o SPEC(vsubst[st,`s:riscvstate`] `read events s`)) THEN
    REWRITE_TAC[facts j;ARITH;WORD_ADD_0;mld_hint_count;mld_hint_index;ADD_CLAUSES;ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN DISCH_THEN(MP_TAC o drop_code) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) THEN
    TRY(ASM_SIMP_TAC[ARITH_RULE(at `t<cap ==> t<hintbytes`)] THEN NO_TAC) in
  let state=ref 0 in
  let steps num=let k= !state in state:=k+num;RV32_IMAGE_STEPS_TAC exec ((k+1)--(k+num)) in
  let single tac=incr state;tac !state in
  let row j=
    let setup=steps 4 in let enter=single(jump (layout "mldsa_polyw1_unpack_32")) in let
      decode=single(dec j) in
    let initialize=steps 4 in let body=single(scan j) in
    let advance=if j<count then steps 6 else ALL_TAC in
    setup THEN enter THEN decode THEN initialize THEN body THEN advance in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h->witness "fill"(MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
    witness "decode" MLDSA_NATIVE_POLYW1_UNPACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    MAP_EVERY X_GEN_TAC [`sig:int32`;`a:int32`;`b:int32`;`tmp:int32`;`x:num->int32`;`B:num->byte`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 64)) (word 64):int32=sp`;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    (if count<k-1 then SUBGOAL_THEN(mk_neg(guard (k-1))) ASSUME_TAC THENL
      [MP_TAC(SPECL[h;n(256*(count+1));n(256*k)] MLD_HINT_COUNT_MONO) THEN REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;ALL_TAC] else ALL_TAC) THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MAP_EVERY setup rows THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(mldsa_vec_word_offsets k)) THEN
    MAP_EVERY (fun j->let q=n(128*j) in SUBGOAL_THEN (vsubst[q,`q:num`]
      `!i. i<128 ==> read(memory :> bytes8(word_add b (word(q+i)))) s0=(B:num->byte)(q+i)`)
      (ASSUME_TAC o REWRITE_RULE(ADD_CLAUSES::offss)) THENL
      [REPEAT STRIP_TAC THEN MATCH_MP_TAC (SPEC (mk_comb(mk_comb(`(+):num->num->num`,q),`i:num`))
         (ASSUME (at `!j. j<highbytes ==> read(memory :> bytes8(word_add b (word j))) s0=(B:num->byte) j`))) THEN ASM_ARITH_TAC;ALL_TAC]) rows THEN
    (let beginsteps=steps ((fillcall-entry)/4) in let enter=single(jump
      (layout "plt_memset")) in let fill=single(MLDSA_SIGNING_CALL_TAC exec "fill"
        [`read events s`;`pc:num`;d;`word 0:int32`;at `word hintbytes:int32`;`read RA s`]) in
     let inits=steps((rowpc-fillcall-4)/4-6) in
     let run=map row rows in
     let finish=if count=k then steps 2 else steps 1 in let ep=steps 15 in
     beginsteps THEN enter THEN fill THEN inits THEN EVERY run THEN finish THEN ep) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_pack_hints_ret;RISCV_JALR_ALIGNED_MASK_WORD;ARITH] THEN REPEAT CONJ_TAC THENL
    ((if count=k then [MATCH_MP_TAC encoding THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_32;DIMINDEX_8;ARITH]] else []) @
      [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let mldsa_sign_wide_pack_hint_full k cap sigoff entry paths =
  let stmt=rhs(concl(REWRITE_CONV[] (vsubst[`\h:num->bool. T`,`reaches:(num->bool)->bool`] (mldsa_sign_wide_pack_hint_stmt k cap sigoff entry)))) in
  let args=[`sig:int32`;`a:int32`;`b:int32`;`tmp:int32`;`x:num->int32`;`B:num->byte`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let finish i=USE_THEN "fill" (fun ext->
    MATCH_MP_TAC (SPECL args (MATCH_MP (SPEC_ALL(el i paths)) ext)) THEN
    ASM_REWRITE_TAC[]) in
  let rec cases i=if i=k then finish i else
    ASM_CASES_TAC(vsubst[mk_small_numeral(256*(i+1)),`n:num`;mk_small_numeral cap,`cap:num`] `mld_hint_count (mld_polyvec_make_hint_32 x B) n<=cap`) THENL
      [cases(i+1);finish i] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fill") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN cases 0);;

let mldsa_sign65_pack_hint_path  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_hint_path 6 55 3248 (layout "mldsa65_pack_sig_h") 0xc2d4 0xc31c
    0xc350 0xc304 0xc388 0xc3d0
    MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_ROW_SCAN);;

let mldsa_sign87_pack_hint_path  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_hint_path 8 75 4544 (layout "mldsa87_pack_sig_h") 0x10708 0x10754
    0x10788 0x1073c 0x107c0 0x10808
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_ROW_SCAN);;
