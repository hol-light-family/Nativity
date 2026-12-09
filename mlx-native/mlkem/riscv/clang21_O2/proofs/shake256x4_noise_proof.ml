(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_absorb_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_squeeze.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_image.ml";;

let rv32_noise_x4_exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake256x4";;

let RV32_NOISE_X4_REALIGN = prove
 (`!lo:int32. aligned 32 (word_add lo (word 1792)) ==>
      word_and (word_add lo (word 352)) (word 4294967264) = word_add lo (word 352)`,
  REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC);;

let rv32_noise_x4_addresses prefix =
  map (fun i -> mk_var(prefix ^ string_of_int i,`:int32`)) (0--3);;

let RV32_NOISE_X4_READ_VAL = prove
 (`!a (s:riscvstate). read(memory :> bytes(a,200)) s =
       val(read(memory :> wbytes a) s:1600 word)`,
  MESON_TAC[KECCAK_READ_STATE]);;

let rv32_noise_x4_branch mode n =
  let functional = mode = Dec_functional and safety = mode = Dec_safety in
  let outs = rv32_noise_x4_addresses "out" and srcs = rv32_noise_x4_addresses "src" in
  let as_function xs =
    let index = `i:num` in
    mk_abs(index,itlist (fun (i,x) rest ->
      mk_cond(mk_eq(index,mk_small_numeral i),x,rest))
      (zip (0--2) (fst(chop_list 3 xs))) (el 3 xs)) in
  let ne = mk_small_numeral n in
  let at specs tm = vsubst specs tm in
  let p i = at [mk_small_numeral i,`i:num`] `word_add lo (word i):int32` in
  let lo = `lo:int32` and local = p 352 and ctx = p 928 in
  let outs_at off = map (fun a -> if off=0 then a else
    at [a,`a:int32`;mk_small_numeral off,`off:num`] `word_add a (word off):int32`) outs in
  let scratch = map p [792;656;520;384] in
  let reduce = DEPTH_CONV (fun tm ->
    if is_binop `EXP` tm then failwith "keep powers for the sponge lemmas"
    else WORD_NUM_RED_CONV tm) in
  let norm = REWRITE_CONV
    [WORD_RULE `word_sub (word_add a x) y:int32 = word_add a (word_sub x y)`;
     GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THENC
    reduce THENC REWRITE_CONV[WORD_ADD_0] in
  let prepare = REWRITE_CONV
    [LET_DEF;LET_END_DEF;MAP;APPEND;RV32_FORALL_FOUR;ALL;PAIRWISE;ALLPAIRS;
     NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THENC norm in
  let base = `\a b c d e g h i k pc (sp:int32) (ra:int32).
    f (a:int32) (b:int32) (c:int32) (d:int32) (e:int32) (g:int32) (h:int32) (i:int32)
      (k:num) (pc:num) (word_sub sp (word 1792)) ra:(32 address_uarch_event)list` in
  let outer,c = strip_forall MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT in
  let libs,ex = dest_imp c in
  let f,all = dest_exists ex in
  let _,body = strip_forall all in
  let branch = vsubst [base,f;as_function outs,`out:num->int32`;
    as_function srcs,`src:num->int32`;ne,`n:num`;p 1792,`sp:int32`] body in
  let args = [`e:(32 address_uarch_event)list`] @ outs @ srcs @
    [`inp:num->byte list`;`pc:num`;`mr:num`;lo;`ra:int32`] in
  let statement = list_mk_forall(outer,mk_imp(libs,mk_exists(f,list_mk_forall(args,
    rhs(concl(prepare branch)))))) in
  let statement,args =
    if functional then dec_correct_stmt statement,tl args
    else if safety then dec_safe_stmt statement ["inp"] (fun clauses -> [hd clauses;last clauses]),
      subtract args [`inp:num->byte list`]
    else statement,args in
  let exec = rv32_noise_x4_exec in
  let step a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
  let jump target at_state = RV32_JALR_STEP_TAC exec
    (at [mk_small_numeral(layout target),`target:num`] `word(pc+target):int32`) at_state in
  let witness label th =
    X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let at_call ?(rewrites=[]) ?(traced=true) label args next =
    let s = mk_var("s" ^ string_of_int(next-1),`:riscvstate`) in
    let args = if traced then `read events s`::args else args in
    USE_THEN label (MP_TAC o CONV_RULE norm o BETA_RULE o REWRITE_RULE rewrites o
      SPECL (map (vsubst[s,`s:riscvstate`]) args)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;APPEND;NONOVERLAPPING_CLAUSES] THEN
      CONV_TAC reduce THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
      CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int next)] in
  let restored next =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
      (mk_var("s" ^ string_of_int(next-1),`:riscvstate`)) in
  let state =
    `\j. keccak_absorb_once_state 136 31 33 (num_of_bytelist((inp:num->byte list) j))` in
  let permuted fn =
    mk_abs(`j:num`,mk_comb(`keccak_f1600`,rhs(concl(BETA_CONV(mk_comb(fn,`j:num`)))))) in
  let state_at ghost next =
    if not safety then ghost else
    let s = mk_var("s" ^ string_of_int(next-1),`:riscvstate`) in
    vsubst[ctx,`a:int32`;s,`s:riscvstate`]
      `\j. read(memory :> wbytes(word_add a (word(200*j)))) s:1600 word` in
  let perm ghost next =
    jump "mlkem_keccakf1600x4_permute" (next-1) THEN restored next THEN
    at_call ~rewrites:(if safety then [RV32_FORALL_FOUR] else [KECCAK_READ_STATE;RV32_FORALL_FOUR]) "perm"
      [ctx;state_at ghost next;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`;local;`read RA s`] next in
  let extract ghost ptrs next =
    jump "mlkem_keccakf1600x4_extract_bytes" (next-1) THEN
    at_call ~rewrites:(if safety then [RV32_NOISE_X4_READ_VAL] else []) "extract"
      ([ctx] @ ptrs @ [state_at ghost next;`136`;`pc:num`;`read RA s`]) next in
  let tail_len = mk_small_numeral (n mod 136) in
  let block = if n=192 then permuted(permuted state) else permuted state in
  let data i =
    let b = rhs(concl(BETA_CONV(mk_comb(block,mk_small_numeral i)))) in
    let exp = mk_small_numeral (8*(n mod 136)) in
    at [b,`b:1600 word`;exp,`exp:num`] `val(b:1600 word) MOD 2 EXP exp` in
  let copy start i =
    let next = if i=0 then start+11 else start+11+6*i in
    let src = el i scratch and dst = el i (outs_at (n/136*136)) in
    step (if i=0 then start+1 else next-5) (next-2) THEN
    jump "plt_memcpy" (next-1) THEN
    at_call ~traced:(not functional) "copy"
      ([`pc:num`;dst;src;mk_comb(`word:num->int32`,tail_len)] @
       (if safety then [] else [data i]) @ [`read RA s`]) next in
  let clear start j ptr size =
    let first = start+1+7*j in
    step first (first+4) THEN jump "plt_memset" (first+5) THEN
    at_call ~traced:(not functional) "clear" [`pc:num`;ptr;`word 0:int32`;
      mk_comb(`word:num->int32`,mk_small_numeral size);`read RA s`] (first+6) in
  let mask = SPEC lo RV32_NOISE_X4_REALIGN in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    (if safety then ALL_TAC else if n=128 then ASM_SIMP_TAC[RV32_SHAKE256_NOISE_128] else
     ASM_SIMP_TAC[RV32_SHAKE256_NOISE_SPLIT_OUTPUT;
       REWRITE_RULE[LET_DEF;LET_END_DEF] RV32_SHAKE256_NOISE_192]) THEN
    REPEAT CONJ_TAC THEN TRY (MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
    (if functional then ALL_TAC else
      W(fun (_,w) -> let _,b = dest_exists w in
      EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`]
                       (lhs(hd(conjuncts b))))) THEN
    REWRITE_TAC[APPEND_NIL;APPEND;GSYM APPEND_ASSOC] THEN
    CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]) in
  let bind label full correct lib =
    let th = MATCH_MP (SPEC_ALL (if functional then correct else full)) lib in
    if functional then LABEL_TAC label th else witness label th in
  prove(statement,
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      bind "absorb" (if safety then RV32_SHAKE256_X4_NOISE_ABSORB_SAFE else RV32_SHAKE256_X4_NOISE_ABSORB)
                    RV32_SHAKE256_X4_NOISE_ABSORB_CORRECT (CONJUNCT1 lib) THEN
      bind "clear" MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL
                   MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT (CONJUNCT1 lib) THEN
      bind "copy" (if safety then MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE
                   else MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL)
                  MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT (CONJUNCT2 lib)) THEN
    witness "perm" RV32_REJ_X4_PERMUTE_FULL THEN
    LABEL_TAC "extract" RV32_REJ_X4_EXTRACT THEN
    (if functional then ALL_TAC else W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w)))) THEN
    MAP_EVERY X_GEN_TAC args THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun i -> ENSURES_PRESERVED_TAC ("saved" ^ string_of_int i)
      (parse_term("S" ^ string_of_int i))) (0--11) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    ASSUME_TAC (UNDISCH mask) THEN
    SUBGOAL_THEN `aligned 16 (word_add lo (word 352):int32)` ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    step 1 16 THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNDISCH mask]) THEN step 17 30 THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN restored 31 THEN
    at_call ~traced:(not functional) "absorb" (srcs @ (if safety then [] else [`\j. num_of_bytelist((inp:num->byte list) j)`]) @
      [`pc:num`;`val(mc:int32)`;`mr:num`;local]) 31 THEN
    (* The full-block loop runs once for 192 bytes. Both sizes use the
       scratch buffers for their final partial block. *)
    step 32 34 THEN
    (if n=128 then ALL_TAC else
      step 35 42 THEN perm state 44 THEN step 45 52 THEN extract (permuted state) outs 54 THEN
      step 55 58 THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN step 59 59) THEN
    let tail = if n=128 then 34 else 59 in
    step (tail+1) (tail+4) THEN
    perm (if n=128 then state else permuted state) (tail+6) THEN
    step (tail+7) (tail+14) THEN extract block scratch (tail+16) THEN
    (if safety then ALL_TAC else MAP_EVERY (fun (i,src) ->
      let s = mk_var("s" ^ string_of_int(tail+16),`:riscvstate`) in
      let b = rhs(concl(BETA_CONV(mk_comb(block,mk_small_numeral i)))) in
      MP_TAC(SPECL [src;`136`;at[b,`b:1600 word`] `val(b:1600 word) MOD 2 EXP 1088`;
                    `0`;tail_len;s] RV32_ABSORB_SLICE) THEN
      ANTS_TAC THENL [CONV_TAC norm THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;DIV_1;EXP;MOD_MOD_EXP_MIN] THEN
      CONV_TAC reduce THEN DISCH_TAC) (zip (0--3) scratch)) THEN
    MAP_EVERY (copy (tail+16)) (0--3) THEN
    (* Clear the four Keccak states and the four partial-block buffers. *)
    MAP_EVERY (fun (i,(ptr,size)) -> clear (tail+45) i ptr size)
      (zip (0--4) ((ctx,800)::map (fun a -> a,136) scratch)) THEN
    step (tail+81) (tail+96) THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN finish);;

let rv32_noise_x4_combine mode case128 case192 =
  let functional = mode = Dec_functional and safety = mode = Dec_safety in
  let stmt = match mode with
    | Dec_joint -> MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
    | Dec_functional -> MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT
    | Dec_safety -> MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT in
  let bind name th =
    if functional then LABEL_TAC name th else
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let simplify = [LET_DEF;LET_END_DEF;MAP;APPEND;RV32_FORALL_FOUR;ALL;PAIRWISE;ALLPAIRS;
    NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    WORD_RULE `word_add (word_sub sp (word 1792)) (word 1792):int32 = sp /\
               word_add (word_sub sp (word 1792)) (word 1796):int32 = word_add sp (word 4)`] in
  let reduce = DEPTH_CONV (fun tm ->
    if is_binop `EXP` tm then failwith "keep powers in the caller's bounds"
    else WORD_NUM_RED_CONV tm) in
  let solve label =
    let lane ptr i = mk_comb(ptr,mk_small_numeral i) in
    let args = (if functional then [] else [`e:(32 address_uarch_event)list`]) @
      map (lane `out:num->int32`) (0--3) @ map (lane `src:num->int32`) (0--3) @
      (if safety then [] else [`inp:num->byte list`]) @
      [`pc:num`;`mr:num`;`word_sub sp (word 1792):int32`;`ra:int32`] in
    USE_THEN label (MP_TAC o CONV_RULE (REWRITE_CONV simplify THENC reduce) o SPECL args) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN CONV_TAC reduce THEN ASM_REWRITE_TAC[]] in
  prove(stmt, REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    bind "f128" (MATCH_MP (SPEC_ALL case128) lib) THEN
    bind "f192" (MATCH_MP (SPEC_ALL case192) lib)) THEN
  (if functional then ALL_TAC else EXISTS_TAC
    `\(a:int32) (b:int32) (c:int32) (d:int32) (g:int32) (h:int32) (i:int32) (j:int32)
       (n:num) (pc:num) (sp:int32) (ra:int32).
       if n=128 then f128 a b c d g h i j n pc (word_sub sp (word 1792)) ra
       else f192 a b c d g h i j n pc (word_sub sp (word 1792)) ra:(32 address_uarch_event)list`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC simplify THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `n=128` THENL
   [SUBST_ALL_TAC (ASSUME `n=128`) THEN solve "f128";
    SUBGOAL_THEN `n=192` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];solve "f192"]]);;

let rv32_noise_x4_rule mode =
  let case128 = rv32_noise_x4_branch mode 128 in
  let case192 = rv32_noise_x4_branch mode 192 in
  rv32_noise_x4_combine mode case128 case192;;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  prove(MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
   MATCH_ACCEPT_TAC(rv32_noise_x4_rule Dec_joint));;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   MATCH_ACCEPT_TAC(rv32_noise_x4_rule Dec_functional));;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  prove(MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
   MATCH_ACCEPT_TAC(rv32_noise_x4_rule Dec_safety));;
