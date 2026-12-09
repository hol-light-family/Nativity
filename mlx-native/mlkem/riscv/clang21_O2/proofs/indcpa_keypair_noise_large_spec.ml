(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;

let RV32_KEYPAIR_SKIP_EMPTY_LANE_STMT =
 `!a b c d rest. MAYCHANGE (CONS a (CONS b (CONS c (CONS (memory :> bytes(d:int32,0)) rest)))) =
                  MAYCHANGE (CONS a (CONS b (CONS c rest)))`;;

let RV32_KEYPAIR_SKIP_EMPTY_LANE = assume_spec RV32_KEYPAIR_SKIP_EMPTY_LANE_STMT;;

let RV32_KEYPAIR_DROP_EMPTY_RANGE th =
  let th = REWRITE_RULE[APPEND] th in
  let h,args = strip_comb(concl th) in
  if not(is_const h && name_of h = "memaccess_inbounds") then th else
  let e,rr,wr = match args with [x;y;z] -> x,y,z | _ -> fail() in
  let clean r = mk_list(filter (fun x -> snd(dest_pair x) <> `0`) (dest_list r),`:int32#num`) in
  let rr' = clean rr and wr' = clean wr in
  if rr=rr' && wr=wr' then th else
  let a = ISPECL[e;rr;rr';wr;wr'] MEMACCESS_INBOUNDS_CONTAINED in
  let incl = prove(lhand(concl a),REWRITE_TAC[ALL;EX;CONTAINED_TRIVIAL;contained;CONTAINED_MODULO_REFL;CONTAINED_MODULO_TRIVIAL;LE_REFL]) in
  MP (MP a incl) th;;

(* K3 passes null in the fourth output position and 255 in the unused
   stack nonce. K4 passes four consecutive polynomials and wipes its
   reused matrix seed area before the first call. *)
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let RV32_INDCPA_NOISE_LARGE_RULE ?(functional=false) ?(safe=false) k noise =
  let start,finish,site1,site2,sigma,regs,live,guard =
    if k=3 then 0xbd4c,0xbdc8,0xbd7c,0xbdc4,10112,[`S7`;`S8`],`read S3 s = word_add sp (word 10112)`,`T` else
    0x33e0,0x3498,0x343c,0x3494,15488,[`S7`;`S8`;`S11`],`read S9 s = word 7 /\ read S11 s = word 3`,
       `~(word_add sp (word 2592) = word 0:int32) /\ ~(word_add sp (word 6688) = word 0:int32)` in
  let sec = 32+256*k and err = 32+1280*k in
  let at = vsubst([mk_abs(`s:riscvstate`,live),`live:riscvstate->bool`;guard,`guard:bool`;
       mk_list(regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] @
       map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
          ["k",k;"sec",sec;"err",err;"size",512*k;"sigma",sigma;"start",start;"finish",finish;"total",2656+sigma+32]) in
  let b = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 32 sp /\
    aligned 4 (mf:int32) /\ aligned 4 (mc:int32) /\ LENGTH sd=32 /\ guard /\
    ALL (nonoverlapping (word_sub sp (word 2656),total)) [word pc,libmlkem_size;ea,el] ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ live s /\
          read(memory :> bytes(word_add sp (word sigma),32)) s = num_of_bytelist sd /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\
          (!j. j<k ==> !i. i<256 ==> let v = ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s) in
              (v == coeff i (mlkem_cbd 2 (mlkem_prf 2 sd (word j)))) (mod &3329) /\ abs v <= &2) /\
          (!j. j<k ==> !i. i<256 ==> let v = ival(read(memory :> bytes16(word_add sp (word(err+512*j+2*i)))) s) in
              (v == coeff i (mlkem_cbd 2 (mlkem_prf 2 sd (word(k+j))))) (mod &3329) /\ abs v <= &2) /\
          (?es. read events s = APPEND es e /\ es = f sp pc /\
           memaccess_inbounds es
            [word_sub sp (word 2656),2656;sp,4;word_add sp (word sec),size;word_add sp (word err),size;
             word_add sp (word sigma),32;word(pc+got_memset),4;word(pc+got_memcpy),4;
             word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el]
            [word_sub sp (word 2656),2656;sp,4;word_add sp (word sec),size;word_add sp (word err),size]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 2656),2656);memory :> bytes(sp,4);
                 memory :> bytes(word_add sp (word sec),size);memory :> bytes(word_add sp (word err),size)])` in
  let claim = list_mk_forall([`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`],
    mk_imp(`memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev`,
      mk_exists(`f:int32->num->(32 address_uarch_event)list`,list_mk_forall(
         [`e:(32 address_uarch_event)list`;`sp:int32`;`sd:byte list`;`pc:num`;`mr:num`],b)))) in
  let sym = "mlkem" ^ string_of_int(256*k) in let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let target = vsubst[mk_small_numeral(layout(sym ^ "_poly_getnoise_eta1_4x")),`ofs:num`] `word(pc+ofs):int32` in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let expand n = CONV_RULE (RAND_CONV EXPAND_CASES_CONV) (REFL(vsubst[mk_small_numeral n,`k:num`] `!j. j<k ==> P j`)) in
  let zero = prove(`aligned 2 (word 0:int32)`,REWRITE_TAC[aligned;VAL_WORD_0;DIVIDES_0;DIMINDEX_32] THEN CONV_TAC NUM_DIVIDES_CONV) in
  let split = MESON[] `(!j i. j<4 /\ Q j /\ i<256 ==> P j i) <=> (!j. j<4 ==> Q j ==> !i. i<256 ==> P j i)` in
  let norm = REWRITE_CONV[LET_DEF;LET_END_DEF;WORD_ZX_WORD] THENC RV32_KEYPAIR_LOCAL_NORM in
  let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let invoke first site base off prior =
    let j = (site-start)/4+1+prior in
    let out = vsubst[mk_small_numeral base,`off:num`;mk_small_numeral k,`k:num`]
     `\i. if i<k then word_add sp (word(off+512*i)) else word 0:int32`
    and nonce = vsubst[mk_small_numeral off,`off:num`;mk_small_numeral k,`k:num`]
     `\j. if j<k then word(off+j):int32 else word 255` in
    RV32_IMAGE_STEPS_TAC exec (first--(j-1)) THEN RV32_JALR_STEP_TAC exec target j THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st j) THEN normal THEN
    REMOVE_THEN "noise" (fun th -> MP_TAC(RV32_KEYPAIR_BLOCK_SPEC (st j) [out;at `word_add sp (word sigma):int32`;
       `sd:byte list`;nonce;`pc:num`;`mr:num`;`sp:int32`;mk_comb(`read RA`,st j)] th) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;split;RV32_FORALL_FOUR;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC norm THEN ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC norm THEN ASM_REWRITE_TAC[zero;NONOVERLAPPING_TRIVIAL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;RV32_KEYPAIR_SKIP_EMPTY_LANE] THEN CONV_TAC norm THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+1)) THEN LABEL_TAC "noise" th) in
  let stmt = rhs(concl(norm claim)) in
  prove((if safe then dec_safe_stmt stmt [] (filter (fun x -> not(is_forall x))) else rv32_keypair_block_stmt functional stmt),REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    bind "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
    bind "wipe" (MATCH_MP(SPEC_ALL (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) (CONJUNCT1 lib))) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;expand k;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if k=3 then ALL_TAC else
     RV32_IMAGE_STEPS_TAC exec (1--9) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 10 THEN
     RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s10:riscvstate` THEN
     FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN normal THEN
     RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @ [`pc:num`;`read A0 s`;`word 0:int32`;`read A2 s`;`read RA s`]) 11) THEN
    invoke (if k=3 then 1 else 12) site1 sec 0 (if k=3 then 0 else 1) THEN
    invoke ((site1-start)/4+3+(if k=3 then 0 else 1)) site2 err k (if k=3 then 1 else 2) THEN
    ENSURES_FINAL_STATE_TAC THEN normal THEN RULE_ASSUM_TAC RV32_KEYPAIR_DROP_EMPTY_RANGE THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_NOISE_K3_FULL = assuming_proofs (fun () -> RV32_INDCPA_NOISE_LARGE_RULE 3 MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_NOISE_K4_FULL = assuming_proofs (fun () -> RV32_INDCPA_NOISE_LARGE_RULE 4 MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
