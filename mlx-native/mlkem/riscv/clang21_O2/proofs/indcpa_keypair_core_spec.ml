(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_product_pack_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_transforms_spec.ml";;

let RV32_INDCPA_KEYPAIR_CORE_RULE ?(functional=false) k trans inner =
  let start,endpc,eta,du,dv,cp,dp,live = match k with
  | 2 -> 0x8a18,0x8af8,3,10,4,`S11`,`S3`,`read S4 s = word_add sp (word 4640)`
  | 3 -> 0xbdc8,0xbeec,2,10,4,`S9`,`S3`,`read S6 s = word_add sp (word 5408)`
  | 4 -> 0x3498,0x35dc,2,11,5,`S9`,`S7`,`read S4 s = word_add sp (word 9248) /\
        read S5 s = word_add sp (word 11296) /\ read S6 s = word_add sp (word 13344)`
  | _ -> fail() in
  let rhooff = 96+1792*k+512*k*k and depth = 48 in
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
    (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ live s /\ read S1 s = pk /\ read S2 s = sk /\
          (!r. r<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+size*r+2*i)))) s = rv32_keypair_mword rho r i) /\
          (!j i. j<k /\ i<256 ==>
            let v = ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s) in
            (v == coeff i (mlkem_cbd eta (mlkem_prf eta sigma (word j)))) (mod &3329) /\ abs v <= &8191) /\
          (!j i. j<k /\ i<256 ==>
            let v = ival(read(memory :> bytes16(word_add sp (word(err+512*j+2*i)))) s) in
            (v == coeff i (mlkem_cbd eta (mlkem_prf eta sigma (word(k+j))))) (mod &3329) /\ abs v <= &8191) /\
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
      `rho:byte list`;`sigma:byte list`;`pc:num`;`mf:num`;`mr:num`],body)))) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let subdepth = 16*(k-1) in
  let offset = if subdepth=48 then [] else [WORD_RULE(vsubst[mk_small_numeral subdepth,`d:num`;mk_small_numeral(48-subdepth),`m:num`]
                `word_sub sp (word d):int32 = word_add (word_sub sp (word 48)) (word m)`)] in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  let lanes base fn off =
    let pred = mk_small_numeral base in
    let p = vsubst[fn,`a:num->int16`;mk_small_numeral off,`off:num`]
     (at `\i r j. (ival((a:num->int16) i) == rv32_keypair_ntt_noise eta sigma (off+r) j) (mod &3329) /\ abs(ival(a i)) <= &23594`) in
    let th = CONV_RULE norm (SPECL[mk_small_numeral k;p] RV32_KEYPAIR_FLATTEN) in
    MP_TAC th THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`i:num`] o check((fun c -> is_forall c && free_in pred c && free_in `mlkem_ntt` c) o concl)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `256*j+i` o check((fun c -> is_forall c && free_in fn c) o concl)) THEN
      ASM_SIMP_TAC[ARITH_RULE(at `j<k /\ i<256 ==> 256*j+i<n`);ARITH_RULE `2*(256*j+i)=512*j+2*i`;
                   GSYM ADD_ASSOC;rv32_keypair_ntt_noise]; DISCH_TAC] in
  prove(rv32_keypair_block_stmt functional (rhs(concl(norm claim))), REPEAT GEN_TAC THEN DISCH_THEN(fun lib -> bind "inner" (MATCH_MP(SPEC_ALL inner) lib)) THEN
    bind "trans" trans THEN RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    REMOVE_THEN "trans" (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC `s0:riscvstate` [`sp:int32`;`sigma:byte list`;
        `pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    RV32_KEYPAIR_GHOST_TAC "sh" (at `word_add sp (word sec):int32`) (256*k) `s1:riscvstate` THEN
    RV32_KEYPAIR_GHOST_TAC "eh" (at `word_add sp (word err):int32`) (256*k) `s1:riscvstate` THEN
    lanes (32+256*k) `sh:num->int16` 0 THEN lanes (32+1280*k) `eh:num->int16` k THEN
    MP_TAC(CONV_RULE norm (SPECL[mk_small_numeral k;`rho:byte list`] RV32_KEYPAIR_MATRIX_WORD)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "inner" (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC `s1:riscvstate` [`sp:int32`;`pk:int32`;`sk:int32`;
      `d:byte list`;`rho:byte list`;`sigma:byte list`;`rv32_keypair_mword rho`;`sh:num->int16`;`eh:num->int16`;
      `pc:num`;`mf:num`;`mr:num`]) THEN
    ASM_SIMP_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;rv32_keypair_scoef] THEN
    (if subdepth=48 then ALL_TAC else ANTS_TAC THENL [REWRITE_TAC offset THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC]) THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE offset) THEN REWRITE_TAC offset THEN REPEAT CONJ_TAC THEN
    FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_CORE_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_CORE_RULE 2 RV32_INDCPA_KEYPAIR_TRANSFORMS_K2 RV32_KEYPAIR_PRODUCT_PACK_K2);;

let RV32_INDCPA_KEYPAIR_CORE_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_CORE_RULE 3 RV32_INDCPA_KEYPAIR_TRANSFORMS_K3 RV32_KEYPAIR_PRODUCT_PACK_K3);;

let RV32_INDCPA_KEYPAIR_CORE_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_CORE_RULE 4 RV32_INDCPA_KEYPAIR_TRANSFORMS_K4 RV32_KEYPAIR_PRODUCT_PACK_K4);;
