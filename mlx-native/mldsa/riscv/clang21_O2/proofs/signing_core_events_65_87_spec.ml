(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_choose_events.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_call_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reached_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_declassified_loop_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_65_87.ml";;

let mldsa_sign_wide_reached_challenge entry ret polyoff coff tau clen framebytes bound tag declass tag_bound =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n ret,`ret:num`;n polyoff,`polyoff:num`;n coff,`coff:num`;
    n tau,`tau:num`;n clen,`clen:num`;n framebytes,`framebytes:num`;n bound,`bound:num`;n tag,`tag:num`;
    lhs(concl declass),mk_var("release",type_of(lhs(concl declass)))] in
  prove(at `!mc mf rb ea el ev pc sp sk mu rnd. rv32_mldsa_wide_image_challenges entry ret polyoff coff tau clen mc mf rb ea el ev /\
   aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
   ALLPAIRS nonoverlapping [sp,framebytes;word_sub sp (word 4480),4480] [word pc,libmldsa_size;ea,el] ==>
   !i. i<=rv32_mldsa_sign_last bound tag ((release:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) sk mu rnd) ==>
    rv32_mldsa_sign_sampler_at entry ret polyoff coff tau clen pc sp mc mf rb ea el ev (FST(release sk mu rnd i))`,
   REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_wide_image_challenges;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
   REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
   TRY(NONOVERLAPPING_TAC THEN NO_TAC) THEN MATCH_MP_TAC MLD_FIPS204_POLY_CHALLENGE_TERMINATES THEN
   REWRITE_TAC[ARITH] THEN FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[ARITH] o CONJUNCT2 o MATCH_MP (SPEC_ALL tag_bound)));;

let MLDSA_SIGN65_REACHED_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign_wide_reached_challenge (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820
    49 48 0x10850
  13106 18 mld_sign_declass_65 MLDSA_SIGN65_REACHED_TAG);;

let MLDSA_SIGN87_REACHED_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign_wide_reached_challenge (layout "mldsa87_poly_challenge") 0x1348c 0x14120
    0x1a120 60 64 0x1a160
  9361 24 mld_sign_declass_87 MLDSA_SIGN87_REACHED_TAG);;

let mldsa_sign_wide_trace name l localoff bound tag enter iter finish =
  let sym def=fst(strip_comb(lhs(concl(SPEC_ALL def)))) in
  let at=vsubst[mk_small_numeral l,`l:num`;mk_small_numeral localoff,`localoff:num`;mk_small_numeral bound,`bound:num`;
    mk_small_numeral tag,`tag:num`;sym enter,mk_var("enter",type_of(sym enter));sym iter,mk_var("iteration",type_of(sym iter));
    sym finish,mk_var("finish",type_of(sym finish))] in
  let body=at `let restore=word_sub sp (word 2032):int32 in let work=word_and (word_sub restore (word localoff)) (word 4294967264) in
    let last=rv32_mldsa_sign_last bound tag D in
    APPEND (finish (mf:int32) (ea:int32) (el:num) (ev:num) (pc:num) work restore (ra:int32) (sig:int32) (~(FST(SND(D last))=tag)):(32 address_uarch_event)list)
     (APPEND (rv32_mldsa_wide_loop_history l tag pc work (\i:num. iteration (mc:int32) mf ea el ev work sig pc (rb:int32)) D [] (SUC last))
      (enter mc mf ea el ev pc restore work sig (m:int32) (n:num) (pre:int32) (k:num) (coins:int32) (sk:int32) (ext:int32) rb (rho:num):(32 address_uarch_event)list))` in
  let args=[`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`;`sig:int32`;`m:int32`;`n:num`;`pre:int32`;`k:num`;
    `sk:int32`;`coins:int32`;`ext:int32`;`rho:num`;`D:num->num#num#(num->int32)#(num->byte)`;`pc:num`;`sp:int32`;`ra:int32`] in
  let ty=itlist (mk_fun_ty o type_of) args (type_of body) in
  let sym=try mk_mconst(name,ty) with Failure _->mk_var(name,ty) in
  new_definition(mk_eq(list_mk_comb(sym,args),body));;
