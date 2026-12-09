(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_scalar_correct_spec.ml";;

let RV32_REJ_SCALAR_ABSORB_CORRECT = RV32_REJ_SCALAR_ABSORB_CORRECT_PROOF ();;

let RV32_REJ_SCALAR_ABI_ALIGNED_CORRECT = rv32_rej_scalar_abi_correct_rule 0 RV32_REJ_SCALAR_ABI_ALIGNED;;

let RV32_REJ_SCALAR_ABI_REALIGNED_CORRECT = rv32_rej_scalar_abi_correct_rule 16 RV32_REJ_SCALAR_ABI_REALIGNED;;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(let args=[`r:int32`;`seed:int32`;`b:byte list`;`pc:num`] in
  let low d=vsubst[mk_small_numeral d,`depth:num`] `word_sub sp (word depth):int32` in
  let body d=
    let alg=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,(if d=1120 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`)),
                   mk_comb(`aligned 32:int32->bool`,low d)),REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN STRIP_TAC THEN
    USE_THEN (if d=1120 then "aligned" else "realigned") (MP_TAC o SPECL(args @
            [`mc:num`;`mr:num`;low d;`ra:int32`])) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alg THEN ASM_REWRITE_TAC[];DISCH_THEN MATCH_ACCEPT_TAC] in
  prove(MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
      LABEL_TAC "aligned" (MATCH_MP(SPEC_ALL RV32_REJ_SCALAR_ABI_ALIGNED_CORRECT) ext) THEN
      LABEL_TAC "realigned" (MATCH_MP(SPEC_ALL RV32_REJ_SCALAR_ABI_REALIGNED_CORRECT) ext)) THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THENL [body 1120;body 1136])));;
