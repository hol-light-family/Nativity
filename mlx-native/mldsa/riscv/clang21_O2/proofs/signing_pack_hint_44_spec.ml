(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_row_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_88_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform.ml";;

let MLDSA_SIGN_HINT_ENCODING_44_STMT =
 `!sig h s:riscvstate.
     (!t. t<80 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word t))) s=mld_hint_index h 1024 t) /\
     read(memory :> bytes8(word_add sig (word 2416))) s=word(mld_hint_count h 256) /\
     read(memory :> bytes8(word_add sig (word 2417))) s=word(mld_hint_count h 512) /\
     read(memory :> bytes8(word_add sig (word 2418))) s=word(mld_hint_count h 768) /\
     read(memory :> bytes8(word_add sig (word 2419))) s=word(mld_hint_count h 1024)
     ==> !t. t<84 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word t))) s=mld_pack_hints 80 4 h t`;;

let MLDSA_SIGN_HINT_ENCODING_44 = assume_spec MLDSA_SIGN_HINT_ENCODING_44_STMT;;

let mldsa_sign44_pack_hint_stmt =
 `!mf ea el ev. memset_full_contract mf ea el ev ==> !sig a b tmp x B pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 a /\ aligned 4 tmp /\
    aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
    PAIRWISE nonoverlapping [word_add sig (word 2336),84;tmp,1024;word_sub stackpointer (word 48),48] /\
    ALLPAIRS nonoverlapping [word_add sig (word 2336),84;tmp,1024;word_sub stackpointer (word 48),48]
                            [a,4096;b,768;word pc,libmldsa_size;ea,el] /\ reaches (mld_polyvec_make_hint_88 x B) ==>
    ?delta. !e cp rb. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
          read PC s=word(pc + mldsa44_pack_sig_h) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [sig;a;b;tmp] s /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add a (word(4*i)))) s=x i) /\
          (!j. j<768 ==> read(memory :> bytes8(word_add b (word j))) s=B j) /\
          read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=ra /\ C_RETURN s=mld_pack_hints_ret 80 4 (mld_polyvec_make_hint_88 x B) /\
          (mld_hint_count (mld_polyvec_make_hint_88 x B) 1024<=80 ==>
            !j. j<84 ==> read(memory :> bytes8(word_add (word_add sig (word 2336)) (word j))) s=
                         mld_pack_hints 80 4 (mld_polyvec_make_hint_88 x B) j) /\
          read events s=APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word 2336),84;tmp,1024;word_sub stackpointer (word 48),48;
                                    a,4096;b,768;word(pc + got_memset),4;ea,el]
                                   [word_add sig (word 2336),84;tmp,1024;word_sub stackpointer (word 48),48])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sig (word 2336),84);memory :> bytes(tmp,1024);memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let mldsa_sign44_pack_hint_guard count =
  let h=`h:num->bool` in
  let bounds=map(fun j->let t=vsubst[mk_small_numeral(256*(j+1)),`endpos:num`] `mld_hint_count h endpos<=80` in
    if j=count then mk_neg t else t) (0--(min 3 count)) in mk_abs(h,list_mk_conj bounds);;

let mldsa_sign44_pack_hint_path count =
  let n=mk_small_numeral and rows=0--(min count 3) in
  let exec=MLDSA_SIGNING_EXEC "sign_pack_hint_44" (layout_range "mldsa44_pack_sig_h") in
  let stmt=rhs(concl(DEPTH_CONV BETA_CONV (vsubst[mldsa_sign44_pack_hint_guard count,`reaches:(num->bool)->bool`] mldsa_sign44_pack_hint_stmt))) in
  let h=`mld_polyvec_make_hint_88 x B` and d=`word_add sig (word 2336):int32` in
  let add p k=if k=0 then p else vsubst[p,`p:int32`;n k,`k:num`] `word_add p (word k):int32` in
  let slice x k=if k=0 then x else mk_abs(`i:num`,mk_comb(x,vsubst[n k,`k:num`] `k+i`)) in
  let bx j=slice `B:num->byte` (192*j) and ax j=slice `x:num->int32` (256*j) in
  let packed j=mk_comb(`mld_polyw1_unpack_88`,bx j) in
  let coeff j=REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
    (SPECL [`192`;`mld_polyw1_unpack_88`;`B:num->byte`;n j] MLD_POLYVEC_UNPACK_COEFF)) in
  let imports=[`cp:num`;`val(mf:int32)`;`rb:num`] in
  let witness label th=X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let guard j=vsubst[n(256*(j+1)),`q:num`] `mld_hint_count (mld_polyvec_make_hint_88 x B) q<=80` in
  let jump va=RV32_JALR_STEP_TAC exec (vsubst[n va,`va:num`] `word(pc+va):int32`) in
  let scanlabel j="scan"^string_of_int j in
  let setup j=MP_TAC(SPECL [`pc:num`;add `a:int32` (1024*j);`tmp:int32`;d;ax j;packed j;h] (el j MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_ROW_SCAN)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;NONOVERLAPPING_TAC THEN NO_TAC;
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[mld_polyvec_make_hint_88] THEN
       CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_SIMP_TAC[coeff j;ADD_CLAUSES]];
      DISCH_THEN(witness(scanlabel j))] in
  let offss=map(fun k->SPEC (n k) (WORD_RULE `!k. word_add b (word(k+i)):int32=word_add (word_add b (word k)) (word i)`)) [192;384;576] in
  let dec j k=MLDSA_SPONGE_CALL_TAC exec "decode" ([`read events s`;`tmp:int32`;add `b:int32` (192*j);bx j;`pc:num`;`read RA s`] @ imports) k in
  let facts j=REWRITE_RULE[rv32_mldsa44_hint_regs;LET_DEF;LET_END_DEF;ARITH] (INST[n j,`row:num`] (SPEC_ALL rv32_mldsa44_hint_row)) in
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
    TRY(ASM_SIMP_TAC[ARITH_RULE `t<80 ==> t<84`] THEN NO_TAC) in
  let state=ref 0 in
  let steps num=let k= !state in state:=k+num;RV32_IMAGE_STEPS_TAC exec ((k+1)--(k+num)) in
  let single tac=incr state;tac !state in
  let row j=let starts=[0x6a50;0x6ad4;0x6b58;0x6bdc] and calls=[0x6a5c;0x6ae4;0x6b68;0x6bec]
    and jumps=[0x6a88;0x6b0c;0x6b90;0x6c10] in
    let a=el j starts and b=el j calls and c=el j jumps in
    let ss=steps((b-a)/4) in let enter=single(jump (layout "mldsa_polyw1_unpack_88")) in let
      decode=single(dec j) in
    let pro=steps((c-b)/4) in let body=single(scan j) in ss THEN enter THEN decode THEN pro THEN body in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h->witness "fill"(MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
    witness "decode" MLDSA_NATIVE_POLYW1_UNPACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    MAP_EVERY X_GEN_TAC [`sig:int32`;`a:int32`;`b:int32`;`tmp:int32`;`x:num->int32`;`B:num->byte`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32=sp`;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    (if count<3 then SUBGOAL_THEN(mk_neg(guard 3)) ASSUME_TAC THENL
      [MP_TAC(SPECL[h;n(256*(count+1));`1024`] MLD_HINT_COUNT_MONO) THEN REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;ALL_TAC] else ALL_TAC) THEN
    SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MAP_EVERY setup rows THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    POLYVEC_SPLIT_TAC 4 THEN RULE_ASSUM_TAC(REWRITE_RULE(mldsa_vec_word_offsets 4)) THEN
    MAP_EVERY (fun j->let q=n(192*j) in SUBGOAL_THEN (vsubst[q,`q:num`]
      `!i. i<192 ==> read(memory :> bytes8(word_add b (word(q+i)))) s0=(B:num->byte)(q+i)`)
      (ASSUME_TAC o REWRITE_RULE(ADD_CLAUSES::offss)) THENL
      [REPEAT STRIP_TAC THEN MATCH_MP_TAC (SPEC (mk_comb(mk_comb(`(+):num->num->num`,q),`i:num`))
         (ASSUME `!j. j<768 ==> read(memory :> bytes8(word_add b (word j))) s0=(B:num->byte) j`)) THEN ASM_ARITH_TAC;ALL_TAC]) rows THEN
    (let beginsteps=steps 23 in let enter=single(jump (layout "plt_memset")) in let
      fill=single(MLDSA_SIGNING_CALL_TAC exec "fill"
        [`read events s`;`pc:num`;d;`word 0:int32`;`word 84:int32`;`read RA s`]) in
     let run=map row rows in
     let finish=if count=4 then steps 3 else steps 1 in let ep=steps 11 in
     beginsteps THEN enter THEN fill THEN EVERY run THEN finish THEN ep) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_pack_hints_ret;RISCV_JALR_ALIGNED_MASK_WORD;ARITH] THEN REPEAT CONJ_TAC THENL
    ((if count=4 then [MATCH_MP_TAC MLDSA_SIGN_HINT_ENCODING_44 THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[WORD_ZX_WORD_SIMPLE;DIMINDEX_32;DIMINDEX_8;ARITH]] else []) @
      [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_PATHS  = assuming_proofs (fun () ->
  map mldsa_sign44_pack_hint_path (0--4));;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let stmt=rhs(concl(REWRITE_CONV[] (vsubst[`\h:num->bool. T`,`reaches:(num->bool)->bool`] mldsa_sign44_pack_hint_stmt))) in
  let args=[`sig:int32`;`a:int32`;`b:int32`;`tmp:int32`;`x:num->int32`;`B:num->byte`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let finish i=USE_THEN "fill" (fun ext->
    MATCH_MP_TAC (SPECL args (MATCH_MP (SPEC_ALL(el i MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_PATHS)) ext)) THEN
    ASM_REWRITE_TAC[]) in
  let rec cases i=if i=4 then finish i else
    ASM_CASES_TAC(vsubst[mk_small_numeral(256*(i+1)),`n:num`] `mld_hint_count (mld_polyvec_make_hint_88 x B) n<=80`) THENL
      [cases(i+1);finish i] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fill") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN cases 0));;
