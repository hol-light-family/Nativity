(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_ntt_cbd_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

let RV32_INDCPA_KEYPAIR_TRANSFORMS_RULE k ntt =
  let entry,exitpc = match k with 2 -> 0x8a18,0x8a34 | 3 -> 0xbdc8,0xbde4 | 4 -> 0x3498,0x34b8 | _ -> fail() in
  let sec = 32+256*k and err = 32+1280*k in
  let at = vsubst(map (fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["sec",sec;"err",err;"k",k;"size",512*k;"eta",(if k=2 then 3 else 2);"entry",entry;"exitpc",exitpc]) in
  let lanes output base off =
    let gen = if output then `mlkem_ntt` else `\(p:(1->num)->int) i. coeff i p` in
    at(vsubst[gen,`transform:((1->num)->int)->num->int`; mk_small_numeral base,`base:num`;
               mk_small_numeral off,`off:num`;mk_small_numeral(if output then 23594 else 8191),`bound:num`]
     `!j i. j < k /\ i < 256 ==>
       let v = ival(read(memory :> bytes16(word_add (word_add sp (word base)) (word(512*j+2*i)))) s) in
       (v == transform (mlkem_cbd eta (mlkem_prf eta sd (word(off+j)))) i) (mod &3329) /\ abs v <= &bound`) in
  let install output = mk_abs(`s:riscvstate`,mk_conj(lanes output sec 0,lanes output err k)) in
  let claim = at(vsubst[install false,`before:riscvstate->bool`; install true,`after:riscvstate->bool`]
   `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\
     ALL (nonoverlapping (word_sub sp (word 48),48+err+size)) [word pc,libmlkem_size]
     ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ before s /\ read events s = e)
        (\s. read PC s = word(pc+exitpc) /\ after s /\
             (?es. read events s = APPEND es e /\ es = f sp pc /\ memaccess_inbounds es
               [word_sub sp (word 48),48;word_add sp (word sec),size;word_add sp (word err),size;
                word(pc+rodata_mlk_zetas),256]
               [word_sub sp (word 48),48;word_add sp (word sec),size;word_add sp (word err),size]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);memory :> bytes(word_add sp (word sec),size);
                    memory :> bytes(word_add sp (word err),size)])`) in
  let claim = mk_exists(`f:int32->num->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`sd:byte list`;`pc:num`;`mc:num`;`mf:num`;`mr:num`],claim)) in
  let sym = "mlkem" ^ string_of_int(256*k) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let target = vsubst[mk_small_numeral(layout(sym ^ "_polyvec_ntt")),`x:num`] `word(pc+x):int32` in
  let norm = REWRITE_CONV[LET_DEF;LET_END_DEF;ADD_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let call reg off i =
    let s = mk_var("s" ^ string_of_int i,`:riscvstate`) in
    RV32_JALR_STEP_TAC exec target i THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN
    USE_THEN "ntt" (MP_TAC o CONV_RULE norm o SPECL[vsubst[s,`s:riscvstate`] `read events (s:riscvstate)`;
       at reg;at `eta:num`;`sd:byte list`;mk_small_numeral off;`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;
       mk_comb(`read RA`,s)]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIRWISE;ALL;NONOVERLAPPING_CLAUSES;GSYM (ARITH_RULE `2 EXP 32 = 4294967296`)] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  let second = if k=4 then 9 else 8 in
  prove(rhs(concl(norm claim)),
    X_CHOOSE_THEN `ntt:int32->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "ntt") ntt THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN call `word_add sp (word sec):int32` 0 3 THEN
    RV32_IMAGE_STEPS_TAC exec (5--(second-1)) THEN call `word_add sp (word err):int32` k second THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_TRANSFORMS_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_TRANSFORMS_RULE 2 RV32_KEYPAIR_NTT_CBD_K2);;
let RV32_INDCPA_KEYPAIR_TRANSFORMS_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_TRANSFORMS_RULE 3 RV32_KEYPAIR_NTT_CBD_K3);;
let RV32_INDCPA_KEYPAIR_TRANSFORMS_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_TRANSFORMS_RULE 4 RV32_KEYPAIR_NTT_CBD_K4);;
