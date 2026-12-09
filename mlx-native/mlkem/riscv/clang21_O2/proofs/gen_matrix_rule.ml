(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_abi_spec.ml";;

let rv32_gen_matrix_full_rule stmt variants =
  let public=[`a:int32`;`seed:int32`;`rho:byte list`;`transposed:int32`;`pc:num`] in
  let low d=vsubst[mk_small_numeral d,`d:num`] `word_sub sp (word d):int32` in
  let name d mode=Printf.sprintf "f%d_%d" d mode in
  let th d mode=el mode (el (if d=3648 then 0 else 1) variants) in
  let f d mode=mk_var(name d mode,type_of(fst(dest_exists(snd(dest_imp(snd(strip_forall(concl(th d mode))))))))) in
  let trace d mode=list_mk_comb(f d mode,public @ [low d;`ra:int32`]) in
  let sel d=mk_cond(`transposed=word 0:int32`,trace d 0,trace d 1) in
  let body d mode=
    let alignment=prove(mk_imp(mk_conj(`aligned 16 (sp:int32)`,(if d=3648 then `aligned 32 (sp:int32)` else `~aligned 32 (sp:int32)`)),
                  mk_comb(`aligned 32:int32->bool`,low d)),REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN STRIP_TAC THEN
    USE_THEN (name d mode) (MP_TAC o SPECL([`e:(32 address_uarch_event)list`] @ public @ [`mr:num`;low d;`ra:int32`])) THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub sp d) d:int32=sp`] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC alignment THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th->ASM_REWRITE_TAC[] THEN
        (MATCH_ACCEPT_TAC(BETA_RULE th) ORELSE
         MATCH_ACCEPT_TAC(REWRITE_RULE[ASSUME `transposed=word 0:int32`] th)))] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib->MAP_EVERY(fun d->MAP_EVERY(fun mode->
      X_CHOOSE_THEN (f d mode) (LABEL_TAC(name d mode)) (MATCH_MP(SPEC_ALL(th d mode)) lib)) [0;1]) [3648;3664]) THEN
    EXISTS_TAC(list_mk_abs(public @ [`sp:int32`;`ra:int32`],mk_cond(`aligned 32 (sp:int32)`,sel 3648,sel 3664))) THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `aligned 32 (sp:int32)` THEN ASM_CASES_TAC `transposed=word 0:int32` THENL
     [body 3648 0;body 3648 1;body 3664 0;body 3664 1]);;
