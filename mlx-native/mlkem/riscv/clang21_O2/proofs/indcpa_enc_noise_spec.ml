(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_large_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_spec.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let rv32_indcpa_enc_noise_rule ?(functional=false) ?(safety=false) k noise scalar =
  let start,finish,sec,err,ep,regs,live,guard,sites=match k with
   | 2 -> 0x8f1c,0x8fac,5152,3104,544,[`S9`;`S10`;`S11`],`\s:riscvstate. T`,`T`,[0x8f90]
   | 3 -> 0xc208,0xc2ac,6944,3872,800,[`S7`;`S9`;`S10`],`\s:riscvstate. T`,`~(word_add sp (word 800)=word 0:int32)`,[0xc258;0xc2a8]
   | 4 -> 0x3b34,0x3c0c,8736,4640,1056,[`S8`;`S9`],
          `\s. read S9 s=word 7 /\ read S11 s=word 3`,
          `~(word_add sp (word 10272)=word 0:int32) /\ ~(word_add sp (word 6176)=word 0:int32)`,[0x3b98;0x3bf0]
   | _ -> failwith "Unsupported ML-KEM rank" in
  let deep=if k=2 then 2912 else 2656 and eta=if k=2 then 3 else 2 in
  let symbol="mlkem"^string_of_int(256*k) and num=mk_small_numeral in
  let saved=list_mk_abs([`s:riscvstate`],list_mk_conj(map2(fun reg off->
      vsubst[reg,`reg:(riscvstate,int32)component`;num off,`off:num`] `read (reg:(riscvstate,int32)component) s=word_add sp (word off)`)
      regs (if k=4 then [err;ep] else [sec;err;ep]))) in
  let at=vsubst([live,`live:riscvstate->bool`;saved,`saved:riscvstate->bool`;guard,`guard:bool`;
     mk_list(regs,type_of `A0`),`regs:((riscvstate,int32)component)list`] @
     map(fun(v,n)->num n,mk_var(v,`:num`)) ["k",k;"sec",sec;"err",err;"ep",ep;"size",512*k;
        "start",start;"finish",finish;"deep",deep;"eta",eta;"total",deep+sec+512*k]) in
  let b = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 32 sp /\
    aligned 4 (mf:int32) /\ aligned 4 (mc:int32) /\ LENGTH sd=32 /\ guard /\
    ALL (nonoverlapping (word_sub sp (word deep),total)) [word pc,libmlkem_size;ea,el;seed,32] ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ read S2 s=seed /\ live s /\
          read(memory :> bytes(seed,32)) s = num_of_bytelist sd /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\ saved s /\
          (!j. j<k ==> !i. i<256 ==> let v = ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s) in
              (v == coeff i (mlkem_cbd eta (mlkem_prf eta sd (word j)))) (mod &3329) /\ abs v <= &eta) /\
          (!j. j<k ==> !i. i<256 ==> let v = ival(read(memory :> bytes16(word_add sp (word(err+512*j+2*i)))) s) in
              (v == coeff i (mlkem_cbd 2 (mlkem_prf 2 sd (word(k+j))))) (mod &3329) /\ abs v <= &2) /\
          (!i. i<256 ==> let v=ival(read(memory :> bytes16(word_add sp (word(ep+2*i)))) s) in
             (v == coeff i (mlkem_cbd 2 (mlkem_prf 2 sd (word(2*k))))) (mod &3329) /\ abs v <= &2) /\
          (?es. read events s = APPEND es e /\ es = f sp seed pc /\
           memaccess_inbounds es
            [word_sub sp (word deep),deep;sp,4;word_add sp (word sec),size;word_add sp (word err),size;word_add sp (word ep),512;
             seed,32;word(pc+got_memset),4;word(pc+got_memcpy),4;
             word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el]
            [word_sub sp (word deep),deep;sp,4;word_add sp (word sec),size;word_add sp (word err),size;word_add sp (word ep),512]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word deep),deep);memory :> bytes(sp,4);
                 memory :> bytes(word_add sp (word sec),size);memory :> bytes(word_add sp (word err),size);memory :> bytes(word_add sp (word ep),512)])` in
  let claim = list_mk_forall([`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`],
    mk_imp(`memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev`,
      mk_exists(`f:int32->int32->num->(32 address_uarch_event)list`,list_mk_forall(
         [`e:(32 address_uarch_event)list`;`sp:int32`;`seed:int32`;`sd:byte list`;`pc:num`;`mr:num`],b)))) in
  if frees claim <> [] || type_vars_in_term claim <> [] then failwith "Open encryption noise statement";
  let stack i=vsubst[num i,`off:num`] `word_add sp (word off):int32` in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC (symbol^"_indcpa_enc") in
  let target=vsubst[num(layout(symbol^(if k=2 then "_poly_getnoise_eta1122_4x" else "_poly_getnoise_eta1_4x"))),`off:num`] `word(pc+off):int32` in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let expand n = CONV_RULE (RAND_CONV EXPAND_CASES_CONV) (REFL(vsubst[mk_small_numeral n,`k:num`] `!j. j<k ==> P j`)) in
  let zero = prove(`aligned 2 (word 0:int32)`,REWRITE_TAC[aligned;VAL_WORD_0;DIVIDES_0;DIMINDEX_32] THEN CONV_TAC NUM_DIVIDES_CONV) in
  let split = MESON[] `(!j i. j<4 /\ Q j /\ i<256 ==> P j i) <=> (!j. j<4 ==> Q j ==> !i. i<256 ==> P j i)` in
  let active = MESON[] `(!j i. j<4 /\ i<256 ==> P j i) <=> (!j. j<4 ==> !i. i<256 ==> P j i)` in
  let norm = REWRITE_CONV[LET_DEF;LET_END_DEF;WORD_ZX_WORD] THENC RV32_KEYPAIR_LOCAL_NORM in
  let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let invoke first site outs nonces prior =
    let j=(site-start)/4+1+prior in
    let table xs = mk_abs(`i:num`,list_mk_icomb "EL" [`i:num`;mk_list(xs,`:int32`)]) in
    let out=table(map(fun x->if x<0 then `word 0:int32` else stack x) outs)
    and nonce=table(map(fun x->mk_comb(`word:num->int32`,num x)) nonces) in
    RV32_IMAGE_STEPS_TAC exec (first--(j-1)) THEN RV32_JALR_STEP_TAC exec target j THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st j) THEN normal THEN
    REMOVE_THEN "noise" (fun th -> MP_TAC(RV32_KEYPAIR_BLOCK_SPEC (st j) [out;`seed:int32`;
       `sd:byte list`;nonce;`pc:num`;`mr:num`;`sp:int32`;mk_comb(`read RA`,st j)] th) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;split;RV32_FORALL_FOUR;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV THENC norm) THEN ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC norm THEN ASM_REWRITE_TAC[zero;NONOVERLAPPING_TRIVIAL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;RV32_KEYPAIR_SKIP_EMPTY_LANE;active;split;RV32_FORALL_FOUR] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV THENC norm) THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+1)) THEN LABEL_TAC "noise" th) in
  let stmt=rhs(concl(norm claim)) in
  let stmt=if safety then dec_safe_stmt stmt [] (filter(fun t->not(is_forall t)))
           else rv32_keypair_block_stmt functional stmt in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    bind "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
    (match scalar with None->ALL_TAC | Some th->bind "scalar" (MATCH_MP(SPEC_ALL th) (CONJUNCT1 lib))) THEN
    bind "wipe" (MATCH_MP(SPEC_ALL (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) (CONJUNCT1 lib))) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;expand k;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if k=3 then ALL_TAC else
      RV32_IMAGE_STEPS_TAC exec (1--6) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 7 THEN
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s7:riscvstate` THEN
      FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN normal THEN
      RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @
       [`pc:num`;`read A0 s`;`word 0:int32`;`read A2 s`;`read RA s`]) 8) THEN
    (match sites with
     | [first] -> invoke 9 first [sec;sec+512;err;err+512] [0;1;2;3] 1
     | [first;second] -> let prior=if k=3 then 0 else 1 in
         invoke (if k=3 then 1 else 9) first [sec;sec+512;sec+1024;(if k=3 then -1 else sec+1536)]
           [0;1;2;(if k=3 then 255 else 3)] prior THEN
         invoke ((first-start)/4+3+prior) second [err;err+512;err+1024;(if k=3 then ep else err+1536)]
           [k;k+1;k+2;k+3] (prior+1)
     | _ -> failwith "Unexpected encryption noise schedule") THEN
    (if k=3 then ALL_TAC else
      let j=(finish-start)/4+length sites+1 in
      RV32_IMAGE_STEPS_TAC exec ((j-5)--(j-1)) THEN RV32_JALR_STEP_TAC exec (vsubst[num(layout(symbol^"_poly_getnoise_eta2")),`off:num`] `word(pc+off):int32`) j THEN
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st j) THEN
      USE_THEN "scalar" (MP_TAC o CONV_RULE norm o REWRITE_RULE[LET_DEF;LET_END_DEF] o
        RV32_KEYPAIR_BLOCK_SPEC (st j) [stack ep;`seed:int32`;`sd:byte list`;
          mk_comb(`word:num->int32`,num(2*k));`pc:num`;`val(mc:int32)`;`mr:num`;`sp:int32`;mk_comb(`read RA`,st j)]) THEN
      ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
      ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
      RISCV_BIGSTEP_TAC exec ("s"^string_of_int(j+1))) THEN
    ENSURES_FINAL_STATE_TAC THEN normal THEN RULE_ASSUM_TAC RV32_KEYPAIR_DROP_EMPTY_RANGE THEN ASM_REWRITE_TAC[] THEN
    (if k=3 then ALL_TAC else
       let offset=WORD_RULE(vsubst[num deep,`d:num`;num(deep-848),`n:num`]
          `word_sub sp (word 848):int32=word_add (word_sub sp (word d)) (word n)`) in
       RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN REWRITE_TAC[offset]) THEN
    REPEAT CONJ_TAC THEN FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_NOISE_K2_FULL = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule 2
  MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL));;
let RV32_INDCPA_ENC_NOISE_K3_FULL = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule 3
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL None);;
let RV32_INDCPA_ENC_NOISE_K4_FULL = assuming_proofs (fun () -> rv32_indcpa_enc_noise_rule 4
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  (Some MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL));;
