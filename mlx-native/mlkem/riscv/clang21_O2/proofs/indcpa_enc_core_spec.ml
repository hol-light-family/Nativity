(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_transforms_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_rows_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_inverse_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_pack_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_product_result_spec.ml";;

(* These four consecutive blocks consume the sampled matrix and noise.
   Keep the machine representatives at each call in the pure FIPS bridge. *)
let rv32_indcpa_enc_core_rule k =
  let nth l=el(k-2)l and num=mk_small_numeral in
  let entry,finish=nth[0x8fac,0x90f4;0xc2ac,0xc424;0x3c0c,0x3dc0] in
  let mat=1568+2304*k and sec=1568+1792*k and tt=1568+1280*k and err=1568+768*k in
  let v=1056+256*k and mu=544+256*k and ep=32+256*k in let u=v+512 in
  let ptr off=vsubst[num off,`off:num`] `word_add sp (word off):int32` in
  let live=match k with 2->[`S3`,mat+1024] | 3->[`S4`,mat] | _->[`S4`,mat+2048;`S5`,mat+4096;`S6`,mat+6144] in
  let written=[`S2`;(if k=2 then `S6` else `S11`);nth[`S3`;`S6`;`S4`]] in
  let result=nth RV32_INDCPA_ENC_RESULT in let params,whole=strip_forall(concl result) in
  let facts=conjuncts(lhand whole) in
  let initfacts=list_mk_conj(map(fun j->el j facts)[0;1;2;5;8;9;10]) in
  let memfun base n f=vsubst[num base,`off:num`;num n,`n:num`;f,`a:num->int16`]
     `!i. i<n ==> read(memory :> bytes16(word_add sp (word(off+2*i)))) s=(a:num->int16) i` in
  let pred=mk_abs(`s:riscvstate`,list_mk_conj(map(fun(r,n)->mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],ptr n)) live @
     [memfun tt (256*k) `TT:num->int16`;memfun err (256*k) `E1:num->int16`;memfun ep 256 `E2:num->int16`;memfun mu 256 `MU:num->int16`])) in
  let at=vsubst([initfacts,`domain:bool`;pred,`initial:riscvstate->bool`;mk_list(written,type_of `SP`),`regs:((riscvstate,int32)component)list`;
     rand(rand whole),`ctvalue:num`] @ map(fun (x,y)->num y,mk_var(x,`:num`))
    ["k",k;"eta",(if k=2 then 3 else 2);"start",entry;"finish",finish;"mat",mat;"sec",sec;"n",256*k;"size",512*k;
     "extent",mat+512*k*k;"total",64+mat+512*k*k;"cs",nth[768;1088;1568]]) in
  let b=at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\ domain /\
       PAIRWISE nonoverlapping [ct,cs;word_sub sp (word 64),total;word pc,libmlkem_size] ==>
       ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
             read PC s=word(pc+start) /\ read SP s=sp /\ read S1 s=ct /\ initial s /\
             (!q. q<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+size*q+2*i)))) s=(X:num->num->int16) q i) /\
             (!j i. j<k /\ i<256 ==> let z=ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s) in
                  (z == coeff i (mlkem_cbd eta (mlkem_prf eta r (word j)))) (mod &3329) /\ abs z<= &8191) /\ read events s=e)
        (\s. read PC s=word(pc+finish) /\ read(memory :> bytes(ct,cs)) s=ctvalue /\
             (?es. read events s=APPEND es e /\ es=f sp ct pc /\
                   memaccess_inbounds es [ct,cs;word_sub sp (word 64),64;sp,extent;word(pc+rodata_mlk_zetas),256]
                                         [ct,cs;word_sub sp (word 64),64;sp,extent]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
         MAYCHANGE [memory :> bytes(ct,cs);memory :> bytes(word_sub sp (word 64),64);memory :> bytes(sp,extent)])` in
  let stmt=mk_exists(`f:int32->int32->num->(32 address_uarch_event)list`,
     list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`ct:int32`] @
     map(fun i->el i params)[0;1;2;3;4;7;8;9] @ [`pc:num`;`mc:num`;`mf:num`;`mr:num`],b)) in
  if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "Open encryption core";
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_indcpa_enc") in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let loc=`sp:int32` and args=[`pc:num`;`mc:num`;`mf:num`;`mr:num`] in
  let state n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let norm=REWRITE_CONV[LET_DEF;LET_END_DEF] THENC RV32_KEYPAIR_LOCAL_NORM in
  let run label data n=
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state(n-1)) THEN
    USE_THEN label (MP_TAC o CONV_RULE norm o SPECL(mk_comb(`read events`,state(n-1))::data @ args)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC norm THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let ghost name base count n=RV32_KEYPAIR_GHOST_TAC name (ptr base) count (state n) in
  let spec=vsubst[`yh:num->int16`,`YH:num->int16`] in
  let fact i=spec(el i facts) in
  let extract fact indices bound source rules =
    SUBGOAL_THEN fact ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC indices THEN STRIP_TAC THEN
      MAP_EVERY(fun tm->SUBGOAL_THEN (rhs(concl(norm tm))) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) bound THEN
      source THEN ASM_SIMP_TAC rules;ALL_TAC] in
  let normtime th=CONV_RULE norm th in
  let stack64=map(fun i->WORD_RULE(vsubst[num i,`i:num`;num(64-i),`j:num`]
                `word_sub sp (word i):int32=word_add (word_sub sp (word 64)) (word j)`)) [16;32;48] in
  prove(rhs(concl(norm stmt)),bind "transform" (nth[RV32_INDCPA_ENC_TRANSFORM_K2;RV32_INDCPA_ENC_TRANSFORM_K3;RV32_INDCPA_ENC_TRANSFORM_K4]) THEN
    bind "rows" (nth[RV32_INDCPA_ENC_ROWS_K2;RV32_INDCPA_ENC_ROWS_K3;RV32_INDCPA_ENC_ROWS_K4]) THEN
    bind "inv" (nth[RV32_INDCPA_ENC_INVERSE_K2;RV32_INDCPA_ENC_INVERSE_K3;RV32_INDCPA_ENC_INVERSE_K4]) THEN
    bind "pack" (nth[RV32_INDCPA_ENC_PACK_K2;RV32_INDCPA_ENC_PACK_K3;RV32_INDCPA_ENC_PACK_K4]) THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    run "transform" [loc;`r:byte list`] 1 THEN ghost "MC" 32 (128*k) 1 THEN
    extract (fact 7) [`j:num`;`p:num`] [at `128*j+p<128*k`]
       (FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`p:num`] o check(fun th->free_in (state 1)(concl th) && free_in `bitreverse7` (concl th))))
       [ARITH_RULE `256*j+2*p=2*(128*j+p)`;GSYM ADD_ASSOC] THEN
    run "rows" [loc;`X:num->num->int16`;`TT:num->int16`;`yh:num->int16`;`MC:num->int16`] 2 THEN
    ghost "U0" u (256*k) 2 THEN ghost "V0" v 256 2 THEN
    SUBGOAL_THEN (fact 3) ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN(at `256*q+2*p<n /\ 256*q+2*p+1<n`) STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      FIRST_X_ASSUM(fun th->let row=MATCH_MP(SPEC `q:num` (check(fun t->free_in (state 2)(concl t) && free_in `rv32_basemul_ok` (concl t) && free_in `X:num->num->int16` (concl t)) th)) (ASSUME(at `q<k`)) in MP_TAC(SPEC `p:num` row)) THEN
      ASM_SIMP_TAC[ARITH_RULE `512*q+4*p=2*(256*q+2*p)`;ARITH_RULE `512*q+4*p+2=2*(256*q+2*p+1)`;GSYM ADD_ASSOC];ALL_TAC] THEN
    extract (fact 4) [`p:num`] [`2*p<256`;`2*p+1<256`]
      (FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check(fun th->free_in (state 2)(concl th) && free_in `rv32_basemul_ok` (concl th) && free_in `TT:num->int16` (concl th))))
      [ARITH_RULE `4*p=2*(2*p)`;ARITH_RULE `4*p+2=2*(2*p+1)`;GSYM ADD_ASSOC] THEN
    run "inv" [loc;`U0:num->int16`;`V0:num->int16`] 3 THEN ghost "U1" u (256*k) 3 THEN ghost "V1" v 256 3 THEN
    extract (fact 11) [`j:num`;`i:num`] [at `256*j+i<n`]
      (FIRST_X_ASSUM(fun th->let row=MATCH_MP(SPEC `j:num` (check(fun t->free_in (state 3)(concl t) && free_in `inverse_ntt` (concl t) && free_in `U0:num->int16` (concl t)) th)) (ASSUME(at `j<k`)) in MP_TAC(SPEC `i:num` row)))
      [ARITH_RULE `512*j+2*i=2*(256*j+i)`;GSYM ADD_ASSOC] THEN
    extract (fact 12) [`i:num`] [] (FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check(fun th->
       free_in (state 3)(concl th) && free_in `inverse_ntt` (concl th) && free_in `V0:num->int16` (concl th)))) [] THEN
    run "pack" [loc;`ct:int32`;`U1:num->int16`;`V1:num->int16`;`E1:num->int16`;`E2:num->int16`;`MU:num->int16`] 4 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE stack64) THEN REWRITE_TAC stack64 THEN REPEAT CONJ_TAC THEN FIRST
     [MATCH_MP_TAC(normtime(SPECL(map spec params)result)) THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN NO_TAC;
      RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_CORE = assuming_proofs (fun () -> map rv32_indcpa_enc_core_rule [2;3;4]);;
