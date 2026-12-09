(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_products_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_finish_spec.ml";;

let RV32_KEYPAIR_PRODUCT_PACK_RULE ?(functional=false) k products finish =
  let start,endpc,eta,du,dv,cp,dp,live = match k with
  | 2 -> 0x8a34,0x8af8,3,10,4,`S11`,`S3`,`read S4 s = word_add sp (word 4640)`
  | 3 -> 0xbde4,0xbeec,2,10,4,`S9`,`S3`,`read S6 s = word_add sp (word 5408)`
  | 4 -> 0x34b8,0x35dc,2,11,5,`S9`,`S7`,`read S4 s = word_add sp (word 9248) /\
        read S5 s = word_add sp (word 11296) /\ read S6 s = word_add sp (word 13344)`
  | _ -> fail() in
  let rhooff = 96+1792*k+512*k*k and depth = 16*(k-1) in
  let at = vsubst([cp,`cp:(riscvstate,int32)component`;dp,`dp:(riscvstate,int32)component`;
                    mk_abs(`s:riscvstate`,live),`live:riscvstate->bool`] @
    map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["start",start;"endpc",endpc;"sec",32+256*k;"pub",32+768*k;"err",32+1280*k;"mat",32+1792*k;
     "k",k;"eta",eta;"du",du;"dv",dv;"n",256*k;"size",512*k;"pre",384*k;"pksize",384*k+32;
     "depth",depth;"rhooff",rhooff;"total",rhooff+depth+32;"scratch",rhooff]) in
  let body = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 (mc:int32) /\
    PAIRWISE nonoverlapping [word_sub sp (word depth),total;pk,pksize;sk,pre] /\
    ALLPAIRS nonoverlapping [word_sub sp (word depth),total;pk,pksize;sk,pre] [word pc,libmlkem_size;ea,el] /\
    mlkem_g(APPEND d [word k]) = rho,sigma /\
    (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
    (!r i. r<k /\ i<n ==> abs(ival(x r i:int16)) <= &4096) /\
    (!r j i. r<k /\ j<k /\ i<256 ==> ival(x r (256*j+i)) = mlkem_sample_ntt(APPEND rho [word j;word r]) i) /\
    (!i. i<n ==> (ival(sh i:int16) == rv32_keypair_scoef eta sigma i) (mod &3329)) /\
    (!i. i<n ==> (ival(eh i:int16) == rv32_keypair_ntt_noise eta sigma (k+i DIV 256) (i MOD 256)) (mod &3329)) /\
    (!i. i<n ==> abs(ival(eh i:int16)) <= &23594) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ live s /\ read S1 s = pk /\ read S2 s = sk /\
          (!r. r<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+size*r+2*i)))) s = x r i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = sh i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(err+2*i)))) s = eh i) /\
          read(memory :> bytes(word_add sp (word rhooff),32)) s = num_of_bytelist rho /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+endpc) /\
          read(memory :> bytes(sk,pre)) s = num_of_bytelist(SND(kpke_keygen (k,eta,2,du,dv) d)) /\
          read(memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(kpke_keygen (k,eta,2,du,dv) d)) /\
          read(memory :> bytes(word_add pk (word pre),32)) s = num_of_bytelist rho /\
          (?es. read events s = APPEND es e /\ es = f sp pk sk pc /\
             memaccess_inbounds es [word_sub sp (word depth),depth;word_add sp (word 32),scratch;
                pk,pksize;sk,pre;word(pc+rodata_mlk_zetas),256;word(pc+got_memcpy),4;ea,el]
              [word_sub sp (word depth),depth;word_add sp (word 32),scratch;pk,pksize;sk,pre]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [(cp:(riscvstate,int32)component);dp] ,, MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);
        memory :> bytes(word_add sp (word 32),scratch);memory :> bytes(pk,pksize);memory :> bytes(sk,pre)])` in
  let claim = list_mk_forall([`mc:int32`;`ea:int32`;`el:num`;`ev:num`],
    mk_imp(`memcpy_full_contract mc ea el ev`,
    mk_exists(`f:int32->int32->int32->num->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`pk:int32`;`sk:int32`;`d:byte list`;
      `rho:byte list`;`sigma:byte list`;`x:num->num->int16`;`sh:num->int16`;`eh:num->int16`;`pc:num`;`mf:num`;`mr:num`],body)))) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let offset = if depth=16 then [] else [WORD_RULE(at(vsubst[mk_small_numeral(depth-16),`m:num`]
                `word_sub sp (word 16):int32 = word_add (word_sub sp (word depth)) (word m)`))] in
  let flat = at `\i r j. (ival((p:num->int16) i) == &169 * rv32_keypair_product k rho
                               (rv32_keypair_ntt_noise eta sigma) r j) (mod &3329)` in
  let flatten = CONV_RULE RV32_KEYPAIR_LOCAL_NORM (SPECL[mk_small_numeral k;flat] RV32_KEYPAIR_FLATTEN_PAIRS) in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  prove(rv32_keypair_block_stmt functional (rhs(concl(norm claim))),REPEAT GEN_TAC THEN DISCH_THEN(fun lib -> bind "finish" (MATCH_MP(SPEC_ALL finish) lib)) THEN
    bind "products" products THEN RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    REMOVE_THEN "products" (MP_TAC o RV32_KEYPAIR_BLOCK_SPEC `s0:riscvstate` [`sp:int32`;`rho:byte list`;
      at `rv32_keypair_ntt_noise eta sigma`;`x:num->num->int16`;`sh:num->int16`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [NONOVERLAPPING_TAC;MAP_EVERY X_GEN_TAC [`r:num`;`j:num`] THEN STRIP_TAC THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `256*r+j` o check(free_in `rv32_keypair_scoef` o concl)) THEN
       ASM_SIMP_TAC[rv32_keypair_scoef;DIV_MOD_ADD_LT;ARITH_RULE(at `r<k /\ j<256 ==> 256*r+j<n`)] ];ALL_TAC] THEN
    RISCV_BIGSTEP_TAC exec "s1" THEN RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    RV32_KEYPAIR_GHOST_TAC "p" (at `word_add sp (word pub):int32`) (256*k) `s1:riscvstate` THEN
    SUBGOAL_THEN (snd(dest_imp(concl flatten))) ASSUME_TAC THENL
     [MATCH_MP_TAC flatten THEN MAP_EVERY X_GEN_TAC [`r:num`;`j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> let gh = check(free_in `p:num->int16` o concl) th in
        MAP_EVERY (fun t -> MP_TAC(CONV_RULE norm (SPEC t gh)))
          [`256*r+2*j`;`256*r+(2*j+1)`]) THEN
      ASM_SIMP_TAC[ARITH_RULE(at `r<k /\ j<128 ==> 256*r+2*j<n /\ 256*r+(2*j+1)<n`);
         ARITH_RULE `2*(256*r+2*j)=512*r+4*j`; ARITH_RULE `2*(256*r+(2*j+1))=512*r+(4*j+2)`] THEN
      REPEAT DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`r:num`;`j:num`] o check(free_in `rv32_keypair_product` o concl)) THEN
      ASM_SIMP_TAC[GSYM ADD_ASSOC]; ALL_TAC] THEN
    REMOVE_THEN "finish" (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC `s1:riscvstate` [`sp:int32`;`pk:int32`;`sk:int32`;`d:byte list`;`rho:byte list`;
        `sigma:byte list`;`sh:num->int16`;`p:num->int16`;`eh:num->int16`;`pc:num`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    (if depth=16 then ALL_TAC else ANTS_TAC THENL [REWRITE_TAC offset THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC]) THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE offset) THEN REWRITE_TAC offset THEN REPEAT CONJ_TAC THEN
    FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;

let RV32_KEYPAIR_PRODUCT_PACK_K2 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_PACK_RULE 2 RV32_KEYPAIR_PRODUCTS_K2 RV32_INDCPA_KEYPAIR_FINISH_K2);;
let RV32_KEYPAIR_PRODUCT_PACK_K3 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_PACK_RULE 3 RV32_KEYPAIR_PRODUCTS_K3 RV32_INDCPA_KEYPAIR_FINISH_K3);;
let RV32_KEYPAIR_PRODUCT_PACK_K4 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCT_PACK_RULE 4 RV32_KEYPAIR_PRODUCTS_K4 RV32_INDCPA_KEYPAIR_FINISH_K4);;
