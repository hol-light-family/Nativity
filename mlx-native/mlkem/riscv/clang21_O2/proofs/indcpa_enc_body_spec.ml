(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_decode_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_domain_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_values_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_matrix_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_noise_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_wipes_spec.ml";;

let rv32_indcpa_enc_body_rule ?(functional=false) ?matrix ?draw ?safe_core ?seed_sites k =
  let nth l=el(k-2)l and num=mk_small_numeral in
  let start,last=nth[0x8c2c,0x9204;0xc024,0xc52c;0x3734,0x3ee8] in
  let deep=nth[3328;3648;3328] and extent=nth[8256;13120;19008] in
  let at=vsubst([nth[`mlkem512`;`mlkem768`;`mlkem1024`],`params:num#num#num#num#num`] @
    map(fun(x,y)->num y,mk_var(x,`:num`)) ["k",k;"n",256*k;"pksize",384*k+32;"packed",384*k;"cs",nth[768;1088;1568];
        "start",start;"finish",last;"deep",deep;"extent",extent;"total",deep+extent;"eta",(if k=2 then 3 else 2)]) in
  let stmt=at `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
    ?f. !e sp ct msg pk coins ek m r pc mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 sp /\ aligned 4 mf /\ aligned 4 mc /\
      (3<=k ==> nonoverlapping (word 0,1) (word_sub sp (word deep),total)) /\
      LENGTH ek=pksize /\ LENGTH m=32 /\ LENGTH r=32 /\
      (!i j. i<k /\ j<k ==> mlkem_samplentt_terminates(APPEND(mlkem_slice packed 32 ek)[word j;word i])) /\
      nonoverlapping (pk,pksize) (word pc,libmlkem_size) /\ nonoverlapping (ct,cs) (word_sub sp (word deep),total) /\
      ALLPAIRS nonoverlapping [ct,cs;word_sub sp (word deep),total] [msg,32;pk,pksize;coins,32;word pc,libmlkem_size;ea,el] ==>
      ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
            read PC s=word(pc+start) /\ read SP s=sp /\ C_ARGUMENTS [ct;msg;pk;coins] s /\
            read(memory :> bytes(ea,el)) s=ev /\ read(memory :> bytes(pk,pksize)) s=num_of_bytelist ek /\
            read(memory :> bytes(msg,32)) s=num_of_bytelist m /\ read(memory :> bytes(coins,32)) s=num_of_bytelist r /\ read events s=e)
       (\s. read PC s=word(pc+finish) /\ C_RETURN s=word 0 /\ read(memory :> bytes(ct,cs)) s=num_of_bytelist(kpke_encrypt params ek m r) /\
            (?es. read events s=APPEND es e /\ es=f sp ct msg pk coins (mlkem_slice packed 32 ek) pc /\
                  memaccess_inbounds es [ct,cs;msg,32;pk,pksize;coins,32;word_sub sp (word deep),deep;sp,extent;
                          ea,el;word(pc+got_memcpy),4;word(pc+got_memset),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192;
                          word(pc+rodata_mlk_zetas),256] [ct,cs;word_sub sp (word deep),deep;sp,extent]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
        MAYCHANGE [memory :> bytes(ct,cs);memory :> bytes(word_sub sp (word deep),deep);memory :> bytes(sp,extent)])` in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_indcpa_enc") in
  let sp=`sp:int32` and pc=`pc:num` and mr=`mr:num` and rho=at `mlkem_slice packed 32 ek` in
  let mc=`val(mc:int32)` and mf=`val(mf:int32)` in
  let norm=REWRITE_CONV[LET_DEF;LET_END_DEF] THENC RV32_KEYPAIR_LOCAL_NORM in
  let bind name th=if is_exists(concl th) then
    X_CHOOSE_THEN(mk_var(name^"_events",type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th else LABEL_TAC name th in
  let st n=mk_var("s"^string_of_int n,`:riscvstate`) in
  let run name data n =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st(n-1)) THEN
    USE_THEN name (MP_TAC o CONV_RULE norm o BETA_RULE o RV32_KEYPAIR_BLOCK_SPEC (st(n-1)) data) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;rv32_enc_matrix_value] THEN
      REPEAT CONJ_TAC THEN FIRST [ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC;FIRST_ASSUM MATCH_ACCEPT_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;rv32_enc_matrix_value] THEN
    CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) in
  let x=mk_comb(`rv32_enc_matrix_value`,rho) in
  let tt=`\i. word((num_of_bytelist ek DIV 2 EXP (12*i)) MOD 4096):int16` and
      mu=`\i. word((3329*(num_of_bytelist m DIV 2 EXP i) MOD 2+1) DIV 2):int16` in
  let ptr n=vsubst[num n,`n:num`] `word_add sp (word n):int32` in
  let ghost name off count=RV32_KEYPAIR_GHOST_TAC name (ptr off) count (st 3) in
  let nonnull off=
    let th=SPECL[at `word_sub sp (word deep):int32`;num(deep+extent);num(deep+off)] ENC_NOISE_INTERIOR_NONZERO in
    MP_TAC(REWRITE_RULE[WORD_RULE(vsubst[num deep,`d:num`;num(deep+off),`n:num`;num off,`j:num`]
                         `word_add (word_sub sp (word d)) (word n):int32=word_add sp (word j)`)] th) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC in
  let rebase=map(fun i->WORD_RULE(vsubst[num deep,`d:num`;num i,`i:num`;num(deep-i),`j:num`]
              `word_sub sp (word i):int32=word_add (word_sub sp (word d)) (word j)`))
             (filter(fun i->i<>deep)[16;64;(if k=2 then 2912 else 2656)]) in
  let facts=conjuncts(lhand(snd(strip_forall(concl(nth RV32_INDCPA_ENC_RESULT))))) in
  let err=1568+768*k and ep=32+256*k in
  let mat=match matrix with Some th->th | None->nth[RV32_ENC_MATRIX_K2_FLAT;RV32_ENC_MATRIX_K3_FULL;RV32_ENC_MATRIX_K4_FULL] in
  let noise=match draw with Some th->th | None->nth[RV32_INDCPA_ENC_NOISE_K2_FULL;RV32_INDCPA_ENC_NOISE_K3_FULL;RV32_INDCPA_ENC_NOISE_K4_FULL] in
  let safety=safe_core<>None in
  let stmt=rhs(concl(norm stmt)) in
  let stmt=if safety then dec_safe_stmt stmt [] (fun q->[hd q;el 1 q;el 3 q])
           else rv32_keypair_block_stmt functional stmt in
  let stmt=match seed_sites with None->stmt | Some sites->
    let vs,b=strip_forall stmt in list_mk_forall(vs,mk_imp(mk_conj(lhand b,sites),rand b)) in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun inputs->
    let lib=(if seed_sites=None then inputs else CONJUNCT1 inputs) in
    bind "matrix" (MATCH_MP(SPEC_ALL mat)
                  (if seed_sites<>None then CONJ(CONJUNCT1 lib)(CONJUNCT2 inputs)
                   else if k=3 then lib else CONJUNCT1 lib)) THEN
    bind "noise" (MATCH_MP(SPEC_ALL noise) lib) THEN
    bind "wipe" (MATCH_MP(SPEC_ALL(nth(if functional then RV32_INDCPA_ENC_WIPES_CORRECT else RV32_INDCPA_ENC_WIPES_FULL)))(CONJUNCT1 lib))) THEN
    bind "decode" (nth RV32_INDCPA_ENC_DECODE) THEN
    bind "core" (match safe_core with Some core->core | None->nth RV32_INDCPA_ENC_CORE) THEN
    (if functional then ALL_TAC else EXISTS_TAC `\(sp:int32) (ct:int32) (msg:int32) (pk:int32) (coins:int32) (rho:byte list) (pc:num).
      APPEND (wipe_events sp pc) (APPEND (core_events sp ct pc) (APPEND (noise_events sp coins pc)
        (APPEND (matrix_events sp rho pc) (decode_events sp msg pk pc)))):(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,rho),`32`)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_MLKEM_SLICE] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    MAP_EVERY nonnull (nth[[];[800];[10272;6176]]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE norm o MATCH_MP(SPECL[num k;rho] RV32_ENC_MATRIX_VALUE)) THEN
    SUBGOAL_THEN(at `!q j. q<k /\ j<k ==> mlkem_samplentt_terminates(APPEND(mlkem_slice packed 32 ek) [word q;word j])`) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    run "decode" [sp;`ct:int32`;`msg:int32`;`pk:int32`;`coins:int32`;`ek:byte list`;`num_of_bytelist m`;pc;mc;mf;mr] 1 THEN
    run "matrix" ([sp;rho;pc] @ (if k=3 then [] else [mc]) @ [mr]) 2 THEN
    run "noise" [sp;`coins:int32`;`r:byte list`;pc;mr] 3 THEN
    (if safety then run "core" [sp;`ct:int32`;pc;mc;mf;mr] 4 else
    ghost "E1" err (256*k) THEN ghost "E2" ep 256 THEN
    SUBGOAL_THEN(el 8 facts) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN(at `256*j+i<n`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      FIRST_X_ASSUM(fun th->let row=MATCH_MP(SPEC `j:num` (check(fun t->free_in (st 3)(concl t) &&
        free_in `mlkem_cbd`(concl t) && can(find_term ((=) (num err)))(concl t)) th)) (ASSUME(at `j<k`)) in
        MP_TAC(SPEC `i:num` row)) THEN ASM_SIMP_TAC[ARITH_RULE `512*j+2*i=2*(256*j+i)`;GSYM ADD_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN(el 9 facts) ASSUME_TAC THENL [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check(fun th->free_in (st 3)(concl th) && free_in `mlkem_cbd`(concl th) &&
         can(find_term ((=) (num ep)))(concl th))) THEN ASM_SIMP_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN (at(vsubst[num(1568+1792*k),`sec:num`]
       `!j i. j<k /\ i<256 ==> let z=ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s3) in
          (z == coeff i (mlkem_cbd eta (mlkem_prf eta r (word j)))) (mod &3329) /\ abs z<= &8191`) |> fun t->rhs(concl(norm t))) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th->let row=MATCH_MP(SPEC `j:num` (check(fun t->free_in (st 3)(concl t) &&
        free_in `mlkem_cbd`(concl t) && can(find_term ((=) (num(1568+1792*k))))(concl t)) th)) (ASSUME(at `j<k`)) in
        MP_TAC(SPEC `i:num` row)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    run "core" [sp;`ct:int32`;x;`ek:byte list`;`m:byte list`;`r:byte list`;tt;`E1:num->int16`;`E2:num->int16`;mu;pc;mc;mf;mr] 4) THEN
    run "wipe" [sp;pc;mc;mr] 5 THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE rebase) THEN REWRITE_TAC rebase THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      REWRITE_TAC[GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_BODY = assuming_proofs (fun () -> map rv32_indcpa_enc_body_rule [2;3;4]);;
