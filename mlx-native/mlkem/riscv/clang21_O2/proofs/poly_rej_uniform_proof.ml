(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_abi_spec.ml";;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(let t=type_of(fst(dest_exists(snd(dest_imp(snd(strip_forall(concl RV32_REJ_SCALAR_ABI_ALIGNED))))))) in
  let f0=mk_var("f0",t) and f16=mk_var("f16",t) in
  let args=[`r:int32`;`seed:int32`;`b:byte list`;`pc:num`] in
  let low d=vsubst[mk_small_numeral d,`depth:num`] `word_sub sp (word depth):int32` in
  let build f d=list_mk_comb(f,args @ [low d;`ra:int32`]) in
  let body d=
    let alg=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,(if d=1120 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`)),
                   mk_comb(`aligned 32:int32->bool`,low d)),REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN STRIP_TAC THEN
    USE_THEN (if d=1120 then "aligned" else "realigned") (MP_TAC o SPECL([`e:(32 address_uarch_event)list`] @ args @
            [`mc:num`;`mr:num`;low d;`ra:int32`])) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alg THEN ASM_REWRITE_TAC[];DISCH_THEN MATCH_ACCEPT_TAC] in
  prove(MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
    REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
      X_CHOOSE_THEN f0 (LABEL_TAC "aligned") (MATCH_MP(SPEC_ALL RV32_REJ_SCALAR_ABI_ALIGNED) ext) THEN
      X_CHOOSE_THEN f16 (LABEL_TAC "realigned") (MATCH_MP(SPEC_ALL RV32_REJ_SCALAR_ABI_REALIGNED) ext)) THEN
    EXISTS_TAC(list_mk_abs(args @ [`sp:int32`;`ra:int32`],mk_cond(`aligned 32 (sp:int32)`,build f0 1120,build f16 1136))) THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [body 1120;body 1136])));;
