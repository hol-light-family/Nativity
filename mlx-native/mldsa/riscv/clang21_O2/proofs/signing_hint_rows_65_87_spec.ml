(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_advance_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm_65_87_spec.ml";;

let mldsa_signing_larger_hint_rows rows entry finish reject framebytes tmpoff choff dstoff t0off bound
    saved r0norm ct0norm advances count =
  let n=mk_small_numeral in
  let at=vsubst[n rows,`rows:num`;n(256*rows),`words:num`;n(1024*rows),`rowbytes:num`;
    n framebytes,`framebytes:num`;n entry,`entry:num`;n tmpoff,`tmpoff:num`;n choff,`choff:num`;n dstoff,`dstoff:num`;
    n bound,`bound:num`;saved,`saved:((riscvstate,int32)component)list`] in
  let coeff=prove(at `!w s2hat t0hat cphat row i. row<rows /\ i<256 ==>
    mld_sign_hint_x rows mld_poly_decompose_lo_32 w s2hat t0hat cphat (256*row+i) =
    mld_poly_add (mld_sign_r0 mld_poly_decompose_lo_32 w s2hat cphat row) (mld_sign_ct0 t0hat cphat row) i`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sign_hint_x] THEN
    ASM_SIMP_TAC[ARITH_RULE(at `row<rows /\ i<256 ==> 256*row+i<256*rows`);DIV_MULT_ADD;MOD_MULT_ADD;MOD_LT;DIV_LT;ARITH;ADD_CLAUSES]) in
  let tag s j=s^string_of_int j in
  let p k=vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let row j t=vsubst[n j,`row:num`] t in
  let src k j=p(k+1024*j) in
  let r0 j=row j `mld_sign_r0 mld_poly_decompose_lo_32 w s2hat cphat row`
  and c j=row j `mld_sign_ct0 t0hat cphat row` in
  let gates=0--(min count (2*rows-1)) and done_rows=0--(count/2-1) in
  let solved g = let cond=if g mod 2=0 then mk_comb(at `\r. mld_poly_chknorm r (word bound)=word 0`,r0(g/2))
                                       else mk_comb(`\r. mld_poly_chknorm r (word 261888)=word 0`,c(g/2)) in
    if g=count then mk_neg cond else cond in
  let words a x=vsubst[a,`a:int32`;x,`X:num->int32`] `!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = X i` in
  let inputs g=let j=g/2 in if g mod 2=0 then
    [words (src 0x20 j) (row j `mld_poly_of s2hat row`);
     words (src dstoff j) (row j `mld_poly_decompose_lo_32 (mld_poly_of w row)`)]
    else [words (src t0off j) (row j `mld_poly_of t0hat row`)] in
  let vars=[`w:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;`cphat:num->int32`] in
  let make vs ts=list_mk_abs(vs,list_mk_conj ts) in
  let guards=make vars (map solved gates) and input=make (`sp:int32`::vars@[`s:riscvstate`]) (flat(map inputs gates)) in
  let out=make (`sp:int32`::vars@[`s:riscvstate`]) (if count<2*rows then [`T`] else
    [at `!i. i<words ==> read(memory :> bytes32(word_add (word_add sp (word dstoff)) (word(4*i)))) s =
                     mld_sign_hint_x rows mld_poly_decompose_lo_32 w s2hat t0hat cphat i`]) in
  let stmt=at(vsubst[guards,mk_var("ok",type_of guards);input,mk_var("input",type_of input);out,mk_var("out",type_of out);
    n(if count=2*rows then finish else reject),`next:num`]
   `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !pc sp mf rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
     ALLPAIRS nonoverlapping [word_add sp (word dstoff),rowbytes;word_add sp (word tmpoff),1024;word_sub sp (word 48),48]
                             [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e (w:num->int32) (s2hat:num->int32) (t0hat:num->int32) (cphat:num->int32).
      ok w s2hat t0hat cphat ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
           read PC s=word(pc+entry) /\ read SP s=sp /\ read S5 s=word bound /\ read S2 s=word 0x40000 /\
           input sp w s2hat t0hat cphat s /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*j)))) s=cphat j) /\
           read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc+next) /\ out sp w s2hat t0hat cphat s /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [sp,framebytes;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word dstoff),rowbytes;word_add sp (word tmpoff),1024;word_sub sp (word 48),48])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (saved:((riscvstate,int32)component)list) ,,
       MAYCHANGE [memory :> bytes(word_add sp (word dstoff),rowbytes);memory :> bytes(word_add sp (word tmpoff),1024);
                  memory :> bytes(word_sub sp (word 48),48)])`) in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_start_"^string_of_int rows) (entry,entry+32) in
  let choose label th=MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    DISCH_THEN(X_CHOOSE_THEN(mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let invoke label j args=let st=mk_var(tag "s" j,`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[st,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec (tag "s" (j+1)) in
  let advance j = invoke (tag "advance" j) (10+3*j) [r0 j;c j;`val(mc:int32)`;`mf:num`;`rb:num`] in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "copy") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MAP_EVERY (fun g->let j=g/2 and low=g mod 2=0 in USE_THEN "copy" (fun h->
      let th=if low then r0norm
             else ct0norm in
      choose (tag "gate" g) (SPECL ([`pc:num`;`sp:int32`] @ (if low then [src 0x20 j;src dstoff j] else [src t0off j]) @
         [if g=count then `T` else `F`;`mf:num`;`rb:num`]) (MATCH_MP (SPEC_ALL th) h)))) gates THEN
    MAP_EVERY (fun j->choose (tag "advance" j) (SPECL[`sp:int32`;`pc:num`] (el j advances))) done_rows THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN
    MAP_EVERY (fun g->let j=g/2 and low=g mod 2=0 in
      invoke (tag "gate" g) (8+3*j+g mod 2)
       ([n j;(if low then `s2hat:num->int32` else `t0hat:num->int32`);`cphat:num->int32`] @ if low then [`w:num->int32`] else []) THEN
      (if not low && g<count then advance j else ALL_TAC)) gates THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    ((if count=2*rows then [MATCH_MP_TAC (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC (n rows) POLYVEC_JOIN)) THEN
        SIMP_TAC[coeff] THEN POLYVEC_CASES_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
        ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[]] else []) @
     [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let mldsa_sign65_hint_rows  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_rows 6 0xec84 0xedd8 0xee24 0x10850 0xe020 0xc120 0xc520 0x1820 261692
  `[S6;S8;S9;S10]` MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_AND_NORM_GATE
  MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HINT_ROW_ADVANCE);;

let mldsa_sign87_hint_rows  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_rows 8 0x135a8 0x136fc 0x13748 0x1a160 0x16920 0x14120 0x14520 0x2020 261768
  `[S7;S8;S9;S10]` MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_AND_NORM_GATE
  MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HINT_ROW_ADVANCE);;
