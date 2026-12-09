(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;

(* The three calls precede the transpose branch at both levels. Identical
   instruction paths suffice for the bounds-only and copying statements. *)
let RV32_GEN_MATRIX_COPIES_RULE k full =
  let symbol = "mlkem"^string_of_int(256*k)^"_gen_matrix" in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol and entry = layout symbol in
  let cell off = vsubst[mk_small_numeral off,`off:num`]
    `read(memory :> bytes(word_add sp (word off),32)) s=h` in
  let post = list_mk_conj((if full then map cell [64;128;192] else []) @
     [`?es. read events s=APPEND es e /\ es=f sp seed pc /\
             memaccess_inbounds es [seed,32;word_add sp (word 64),160;ea,el;word(pc+got_memcpy),4]
                                   [word_add sp (word 64),160]`]) in
  let stmt = vsubst[(if full then `memcpy_full_contract` else `memcpy_safety_contract`),
                     `contract:int32->int32->num->num->bool`;
        mk_small_numeral(entry+0x1a0),`first:num`;mk_small_numeral(entry+0x1dc),`last:num`;
        list_mk_abs([`s:riscvstate`;`e:(32 address_uarch_event)list`;`sp:int32`;`seed:int32`;`h:num`;`pc:num`;
                     `ea:int32`;`el:num`;`f:int32->int32->num->(32 address_uarch_event)list`],post),
        `P:riscvstate->(32 address_uarch_event)list->int32->int32->num->num->int32->num->
          (int32->int32->num->(32 address_uarch_event)list)->bool`]
    `!(mc:int32) ea el ev. contract mc ea el ev ==> ?f:int32->int32->num->(32 address_uarch_event)list.
       !e sp seed (h:num) pc mf mr.
       aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
       ALL (nonoverlapping (word_add sp (word 64),160)) [word pc,libmlkem_size;ea,el;seed,32] ==>
       ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
             read PC s=word(pc+first) /\ read SP s=sp /\ read S3 s=seed /\
             read(memory :> bytes(seed,32)) s=h /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
        (\s. read PC s=word(pc+last) /\ P s e sp seed h pc ea el f)
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 64),160)])` in
  let copy = if full then MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL
                     else MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE in
  let invoke n =
    let state = mk_var("s"^string_of_int(n+4),`:riscvstate`) in
    RV32_IMAGE_STEPS_TAC exec (n--(n+3)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` (n+4) THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS state THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY o
                check(free_in state o concl)) THEN
    RV32_RANDOM_CALL_TAC exec "copy"
      ([`read events s`;`pc:num`;`read A0 s`;`seed:int32`;`word 32:int32`] @
       (if full then [`h:num`] else []) @ [`read RA s`]) (n+5) in
  prove(stmt, REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    let th=MATCH_MP(SPEC_ALL copy) lib in
    X_CHOOSE_THEN(mk_var("copy",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "copy") th) THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                   MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN MAP_EVERY invoke [1;7;13] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC
       (subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]; MONOTONE_MAYCHANGE_TAC]);;

let RV32_GEN_MATRIX_COPIES_K3_FULL = assuming_proofs (fun () -> RV32_GEN_MATRIX_COPIES_RULE 3 true);;
let RV32_GEN_MATRIX_COPIES_K4_FULL = assuming_proofs (fun () -> RV32_GEN_MATRIX_COPIES_RULE 4 true);;
let RV32_GEN_MATRIX_COPIES_K3_SAFE = assuming_proofs (fun () -> RV32_GEN_MATRIX_COPIES_RULE 3 false);;
let RV32_GEN_MATRIX_COPIES_K4_SAFE = assuming_proofs (fun () -> RV32_GEN_MATRIX_COPIES_RULE 4 false);;
