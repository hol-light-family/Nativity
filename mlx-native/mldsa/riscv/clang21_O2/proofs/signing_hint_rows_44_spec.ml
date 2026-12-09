(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_advance_44_spec.ml";;

let MLDSA_SIGN44_HINT_X_ROW_STMT =
 `!w s2hat t0hat cphat row i. row<4 /\ i<256 ==>
    mld_sign_hint_x 4 mld_poly_decompose_lo_88 w s2hat t0hat cphat (256*row+i) =
    mld_poly_add (mld_sign_r0 mld_poly_decompose_lo_88 w s2hat cphat row) (mld_sign_ct0 t0hat cphat row) i`;;

let MLDSA_SIGN44_HINT_X_ROW = assume_spec MLDSA_SIGN44_HINT_X_ROW_STMT;;

(* Number of passing tests in program order: r0 then ct0 in each row.
   A rejected attempt branches before reading the next norm input. *)
let mldsa_sign44_hint_rows count =
  let n=mk_small_numeral and tag s j=s^string_of_int j in
  let p k=vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let row j t=vsubst[n j,`row:num`] t in
  let src k j=p(k+1024*j) in
  let r0 j=row j `mld_sign_r0 mld_poly_decompose_lo_88 w s2hat cphat row`
  and c j=row j `mld_sign_ct0 t0hat cphat row` in
  let gates=0--(min count 7) and done_rows=0--(count/2-1) in
  let solved g = let cond=if g mod 2=0 then mk_comb(`\r. mld_poly_chknorm r (word 95154)=word 0`,r0(g/2))
                                       else mk_comb(`\r. mld_poly_chknorm r (word 95232)=word 0`,c(g/2)) in
    if g=count then mk_neg cond else cond in
  let words a x=vsubst[a,`a:int32`;x,`X:num->int32`] `!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = X i` in
  let inputs g=let j=g/2 in if g mod 2=0 then
    [words (src 0x20 j) (row j `mld_poly_of s2hat row`);
     words (src 0x7920 j) (row j `mld_poly_decompose_lo_88 (mld_poly_of w row)`)]
    else [words (src 0x1020 j) (row j `mld_poly_of t0hat row`)] in
  let vars=[`w:num->int32`;`s2hat:num->int32`;`t0hat:num->int32`;`cphat:num->int32`] in
  let make vs ts=list_mk_abs(vs,list_mk_conj ts) in
  let guards=make vars (map solved gates) and input=make (`sp:int32`::vars@[`s:riscvstate`]) (flat(map inputs gates)) in
  let out=make (`sp:int32`::vars@[`s:riscvstate`]) (if count<8 then [`T`] else
    [`!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7920)) (word(4*i)))) s =
                     mld_sign_hint_x 4 mld_poly_decompose_lo_88 w s2hat t0hat cphat i`]) in
  let stmt=vsubst[guards,mk_var("ok",type_of guards);input,mk_var("input",type_of input);out,mk_var("out",type_of out);
    n(if count=8 then 0xa8a0 else 0xa8f0),`next:num`]
   `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !pc sp mf rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
     ALLPAIRS nonoverlapping [word_add sp (word 0x7920),4096;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48]
                             [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e (w:num->int32) (s2hat:num->int32) (t0hat:num->int32) (cphat:num->int32).
      ok w s2hat t0hat cphat ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
           read PC s=word(pc+0xa748) /\ read SP s=sp /\ read(memory :> bytes32(word_add sp (word 28))) s=word 95154 /\
           input sp w s2hat t0hat cphat s /\
           (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*j)))) s=cphat j) /\
           read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc+next) /\ out sp w s2hat t0hat cphat s /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [sp,0xac40;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word 0x7920),4096;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S10;S11] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x7920),4096);memory :> bytes(word_add sp (word 0x8c20),1024);
                  memory :> bytes(word_sub sp (word 48),48)])` in
  let exec=MLDSA_SIGNING_EXEC "sign_hint_start_44" (0xa748,0xa768) in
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
      let th=if low then MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_AND_NORM_GATE
             else MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_AND_NORM_GATE in
      choose (tag "gate" g) (SPECL ([`pc:num`;`sp:int32`] @ (if low then [src 0x20 j;src 0x7920 j] else [src 0x1020 j]) @
         [if g=count then `T` else `F`;`mf:num`;`rb:num`]) (MATCH_MP (SPEC_ALL th) h)))) gates THEN
    MAP_EVERY (fun j->choose (tag "advance" j) (SPECL[`sp:int32`;`pc:num`] (el j MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROW_ADVANCE))) done_rows THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN
    MAP_EVERY (fun g->let j=g/2 and low=g mod 2=0 in
      invoke (tag "gate" g) (8+3*j+g mod 2)
       ([n j;(if low then `s2hat:num->int32` else `t0hat:num->int32`);`cphat:num->int32`] @ if low then [`w:num->int32`] else []) THEN
      (if not low && g<count then advance j else ALL_TAC)) gates THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    ((if count=8 then [MATCH_MP_TAC (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC `4` POLYVEC_JOIN)) THEN
        SIMP_TAC[MLDSA_SIGN44_HINT_X_ROW] THEN POLYVEC_CASES_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
        ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[]] else []) @
     [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROWS  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_rows (0--8));;
