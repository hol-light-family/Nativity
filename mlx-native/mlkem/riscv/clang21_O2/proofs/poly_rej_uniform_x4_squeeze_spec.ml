(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_permute_spec.ml";;

let RV32_REJ_SQUEEZE4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_shake128x4_squeezeblocks";;

(* The first squeeze asks for three blocks and each refill asks for one.
   Keep all 168-byte blocks at their individual offsets for the stream lemma. *)
let rv32_rej_squeeze4_rule blocks =
  let all f = map f (0--3) in
  let ptr j = mk_var("d"^string_of_int j,`:int32`) in
  let plus p n = if n=0 then p else vsubst[p,`p:int32`;mk_small_numeral n,`n:num`] `word_add p (word n):int32` in
  let x = `x:num->1600 word` and jj = `j:num` in
  let state j = mk_comb(x,mk_small_numeral j) in
  let rec iter i s = if i=0 then s else mk_comb(`keccak_f1600`,iter (i-1) s) in
  let st j i = vsubst[plus `a:int32` (200*j),`p:int32`;iter i (state j),`S:1600 word`]
    `read(memory :> bytes(p,200)) s = val(S:1600 word)` in
  let out j i = vsubst[plus (ptr j) (168*i),`d:int32`;iter (i+1) (state j),`S:1600 word`]
    `read(memory :> bytes(d,168)) s = val(S:1600 word) MOD 2 EXP 1344` in
  let frame = `word_sub sp (word 336):int32,336` in
  let regions = map(fun j->mk_pair(ptr j,mk_small_numeral(168*blocks))) (0--3) @ [`(a:int32),800`;frame] in
  let ws = mk_list(regions,`:int32#num`) in
  let mem = mk_list(map(fun r -> vsubst[r,`r:int32#num`] `memory :> bytes(r:int32#num)`) regions,
                    type_of `memory :> bytes(r:int32#num)`) in
  let at = vsubst[ws,`ws:(int32#num)list`;mem,`ms:((riscvstate,num)component)list`] in
  let args = mk_list(all ptr @ [mk_comb(`word:num->int32`,mk_small_numeral blocks);`a:int32`],`:int32`) in
  let req = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 4 (a:int32) /\
                  aligned 16 (sp:int32) /\ aligned 4 (ra:int32) /\
                  PAIRWISE nonoverlapping (APPEND ws [(word pc:int32),libmlkem_size])` in
  let pred l = mk_abs(`s:riscvstate`,list_mk_conj l) in
  let pre = pred([`ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr)`;
    `read PC s=word(pc+mlkem_shake128x4_squeezeblocks)`;`read SP s=sp`;`read RA s=ra`;
    vsubst[args,`args:int32 list`] `C_ARGUMENTS args s`;`read events s=e`] @ all(fun j -> st j 0)) in
  let trargs = [`a:int32`] @ all ptr @ [`pc:num`;`word_sub sp (word 336):int32`;`ra:int32`] in
  let f = mk_var("f",itlist mk_fun_ty (map type_of trargs) `:(32 address_uarch_event)list`) in
  let post = pred([`read PC s=ra`] @ all(fun j->st j blocks) @ flat(map(fun i -> all(fun j -> out j i)) (0--(blocks-1))) @
    [vsubst[list_mk_comb(f,trargs),`tr:(32 address_uarch_event)list`] (at
       `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es
                       (APPEND ws [word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws`)]) in
  let intro = [`e:(32 address_uarch_event)list`;`a:int32`] @ all ptr @ [x;`pc:num`;`mc:num`;`mf:num`;`mr:num`] in
  let stmt = mk_exists(f,list_mk_forall(intro@[`sp:int32`;`ra:int32`],
    mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;
      at `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (ms:((riscvstate,num)component)list)`]))) in
  let exec = RV32_REJ_SQUEEZE4_EXEC in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] THENC
             DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV in
  let full = CONV_RULE norm (REWRITE_RULE[RV32_FORALL_FOUR;KECCAK_READ_STATE] RV32_REJ_X4_PERMUTE_FULL) in
  let call i n =
    let s = mk_var("s"^string_of_int(n-1),`:riscvstate`) in
    let ghost = mk_abs(jj,iter i (mk_comb(x,jj))) in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    USE_THEN "perm" (MP_TAC o CONV_RULE norm o SPECL[mk_comb(`read events`,s);`a:int32`;ghost;
       `pc:num`;`mc:num`;`mf:num`;`mr:num`;mk_comb(`read SP`,s);mk_comb(`read RA`,s)]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
                    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_ADD_0] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let copy i n =
    let s = mk_var("s"^string_of_int(n-1),`:riscvstate`) in
    let ghost = mk_abs(jj,iter (i+1) (mk_comb(x,jj))) in
    MP_TAC(BETA_RULE(SPECL([mk_comb(`read events`,s);`a:int32`] @ all (fun j -> plus(ptr j)(168*i)) @
                             [ghost;`168`;`pc:num`;mk_comb(`read RA`,s)]) RV32_REJ_X4_EXTRACT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let rec squeeze i n =
    if i=blocks then RV32_IMAGE_STEPS_TAC exec (n--(n+8)) else
    RV32_IMAGE_STEPS_TAC exec (n--(n+1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_keccakf1600x4_permute):int32` (n+2) THEN call i (n+3) THEN
    RV32_IMAGE_STEPS_TAC exec ((n+4)--(n+11)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_keccakf1600x4_extract_bytes):int32` (n+12) THEN copy i (n+13) THEN
    RV32_IMAGE_STEPS_TAC exec ((n+14)--(n+19)) THEN squeeze (i+1) (n+20) in
  prove(stmt,
    X_CHOOSE_THEN `perm:int32->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "perm") full THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN MAP_EVERY X_GEN_TAC intro THEN
    WORD_FORALL_OFFSET_TAC 336 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;APPEND;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (parse_term("S"^string_of_int j))) (0--5) THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--15) THEN squeeze 0 16 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32=sp`]) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,b=dest_exists w in
      EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
    REWRITE_TAC[APPEND_NIL;APPEND;GSYM APPEND_ASSOC] THEN
    CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_REJ_X4_SQUEEZE_1 = assuming_proofs (fun () -> rv32_rej_squeeze4_rule 1);;
let RV32_REJ_X4_SQUEEZE_3 = assuming_proofs (fun () -> rv32_rej_squeeze4_rule 3);;
