(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_abi_spec.ml";;

let rv32_indcpa_enc_full_rule ?(functional=false) k stmt variants =
  let base=el(k-2)[11648;16832;22400] and num=mk_small_numeral in
  let outer,b=strip_forall stmt in let f,all=dest_exists(rand b) in
  let args,_=strip_forall all and sp=`sp:int32` in
  let low d=vsubst[num d,`d:num`] `word_sub sp (word d):int32` in
  let tag d=if d=base then "aligned" else "realigned" in
  let g d=mk_var(tag d,type_of f) in
  let fixed=[`ct:int32`;`msg:int32`;`pk:int32`;`coins:int32`;`rho:byte list`;`pc:num`;sp;`ra:int32`] in
  let trace d=list_mk_comb(g d,map(fun v->if v=sp then low d else v) fixed) in
  let body d =
    let flag=if d=base then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)` in
    let alg=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,flag),mk_comb(`aligned 32:int32->bool`,low d)),
                  REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
    USE_THEN(tag d)(MP_TAC o SPECL(map(fun v->if v=sp then low d else v) (if functional then tl args else args))) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alg THEN ASM_REWRITE_TAC[];DISCH_THEN MATCH_ACCEPT_TAC] in
  prove((if functional then dec_correct_stmt stmt else stmt),MAP_EVERY X_GEN_TAC outer THEN DISCH_THEN(fun ext->MAP_EVERY(fun (d,th)->
      RV32_KEYPAIR_BIND_BLOCK (tag d) (MP(SPECL outer th) ext)) [base,hd variants;base+16,el 1 variants]) THEN
    (if functional then ALL_TAC else EXISTS_TAC(list_mk_abs(fixed,mk_cond(`aligned 32 (sp:int32)`,trace base,trace(base+16))))) THEN
    MAP_EVERY X_GEN_TAC (if functional then tl args else args) THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [body base;body(base+16)]);;
