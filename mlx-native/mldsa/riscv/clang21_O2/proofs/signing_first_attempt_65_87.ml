(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_return_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_fips204_44_spec.ml";;

(* Matrix expansion chooses its trace from the public 32-byte rho, before
   the rest of the secret key, the signing coins or the message. *)
let mldsa_signing_larger_entry_to_first_attempt exec entry localoff matret head ~lanes:(l,k) ~depth
    loopregs init matrix matrix_return =
  let n=mk_small_numeral in
  let t0off=32+1024*k and s1off=32+2048*k in
  let matoff=s1off+1024*l in
  let rhooff=matoff+1024*k*l in
  let sigbytes,stride,etaunpack=match k with
    | 4 -> 2420,96,`mld_polyeta_unpack_2`
    | 6 -> 3309,128,`mld_polyeta_unpack_4`
    | 8 -> 4627,96,`mld_polyeta_unpack_2`
    | _ -> failwith "mldsa_signing_entry_to_matrix" in
  let skbytes=128+(l+k)*stride+416*k in
  let at tm=rhs(concl(DEPTH_CONV BETA_CONV(vsubst
    [n entry,`entry:num`;n localoff,`localoff:num`;n matret,`matret:num`;
     n matoff,`matoff:num`;n rhooff,`rhooff:num`;n(rhooff+128),`muoff:num`;n(rhooff+192),`seedoff:num`;n(256*k*l),`matwords:num`;n head,`head:num`;
     n(rhooff+256),`workbytes:num`;n t0off,`t0off:num`;n s1off,`s1off:num`;
     n l,`lanesl:num`;n k,`lanesk:num`;n(256*l),`lwords:num`;n(256*k),`kwords:num`;
     n sigbytes,`sigbytes:num`;n skbytes,`skbytes:num`;n stride,`stride:num`;
     etaunpack,mk_var("etaunpack",type_of etaunpack);loopregs,`loopregs:int32->riscvstate->bool`] tm))) in
  prove
 (at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !pc restore work sig m n pre k coins sk ext rb rho.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\ aligned 16 restore /\
    word_and (word_sub restore (word localoff)) (word 4294967264) = work /\
    rho < 2 EXP 256 /\ aligned 4 mc /\ aligned 4 mf /\ n < 2 EXP 32 /\ k < 2 EXP 32 /\ (~(ext = word 0:int32) ==> 64 <= n) /\
    PAIRWISE nonoverlapping [word_sub work (word 5072),5072;work,workbytes;word_add restore (word 1980),52] /\
    ALLPAIRS nonoverlapping [word_sub work (word 5072),5072;work,workbytes;word_add restore (word 1980),52]
                            [sig,sigbytes;m,n;pre,k;coins,32;sk,skbytes;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e skl ml prel rndl saved ra.
        mld_sk_rho (\j. EL j skl) = rho /\ LENGTH skl = skbytes /\ LENGTH ml = n /\ LENGTH prel = k /\ LENGTH rndl = 32 ==>
      ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+entry) /\ read SP s = word_add restore (word 2032) /\
             read RA s = ra /\ C_ARGUMENTS [sig;m;word n;pre;word k;coins;sk;ext] s /\
             read S0 s = saved 0 /\
             read S1 s = saved 1 /\
             read S2 s = saved 2 /\
             read S3 s = saved 3 /\
             read S4 s = saved 4 /\
             read S5 s = saved 5 /\
             read S6 s = saved 6 /\
             read S7 s = saved 7 /\
             read S8 s = saved 8 /\
             read S9 s = saved 9 /\
             read S10 s = saved 10 /\
             read S11 s = saved 11 /\
             read(memory :> bytes(m,n)) s = num_of_bytelist ml /\ read(memory :> bytes(pre,k)) s = num_of_bytelist prel /\
             read(memory :> bytes(coins,32)) s = num_of_bytelist rndl /\ read(memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+head) /\ read SP s = work /\ read S0 s = word_add restore (word 2032) /\ read S1 s = sig /\
             loopregs work s /\
             (!i. i<matwords ==> read(memory :> bytes32(word_add (word_add work (word matoff)) (word(4*i)))) s =
                                 mld_polyvec_matrix_expand lanesl rho i) /\
             read(memory :> bytes32(word_add restore (word 2028))) s = ra /\
             read(memory :> bytes32(word_add restore (word 2024))) s = saved 0 /\
             read(memory :> bytes32(word_add restore (word 2020))) s = saved 1 /\
             read(memory :> bytes32(word_add restore (word 2016))) s = saved 2 /\
             read(memory :> bytes32(word_add restore (word 2012))) s = saved 3 /\
             read(memory :> bytes32(word_add restore (word 2008))) s = saved 4 /\
             read(memory :> bytes32(word_add restore (word 2004))) s = saved 5 /\
             read(memory :> bytes32(word_add restore (word 2000))) s = saved 6 /\
             read(memory :> bytes32(word_add restore (word 1996))) s = saved 7 /\
             read(memory :> bytes32(word_add restore (word 1992))) s = saved 8 /\
             read(memory :> bytes32(word_add restore (word 1988))) s = saved 9 /\
             read(memory :> bytes32(word_add restore (word 1984))) s = saved 10 /\
             read(memory :> bytes32(word_add restore (word 1980))) s = saved 11 /\
             read(memory :> bytes(word_add work (word rhooff),32)) s = mld_sk_rho (\j. EL j skl) /\
             read(memory :> bytes(word_add work (word muoff),64)) s = num_of_bytelist(rv32_mldsa_mu ext skl ml prel) /\
             read(memory :> bytes(word_add work (word seedoff),64)) s = mld_sign_rhoprime (\j. EL (32+j) skl)
                (num_of_bytelist rndl) (num_of_bytelist(rv32_mldsa_mu ext skl ml prel)) /\
             (!j. j<lwords ==> read(memory :> bytes32(word_add (word_add work (word s1off)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_s1 etaunpack stride (\j. EL j skl)) j) /\
             (!j. j<kwords ==> read(memory :> bytes32(word_add (word_add work (word 0x20)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_s2 lanesl etaunpack stride (\j. EL j skl)) j) /\
             (!j. j<kwords ==> read(memory :> bytes32(word_add (word_add work (word t0off)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_t0 lanesk lanesl stride (\j. EL j skl)) j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [work,workbytes;word_sub work (word 5072),5072;word_add restore (word 1980),52;
                        m,n;pre,k;coins,32;sk,skbytes;word(pc + rodata_mld_zetas),1024;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                        word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                       [work,workbytes;word_sub work (word 5072),5072;word_add restore (word 1980),52])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
         MAYCHANGE [memory :> bytes(work,workbytes);memory :> bytes(word_sub work (word 5072),5072);
                    memory :> bytes(word_add restore (word 1980),52)])`,
  let stat = [`pc:num`;`restore:int32`;`work:int32`;`sig:int32`;`m:int32`;`n:num`;`pre:int32`;`k:num`;
              `coins:int32`;`sk:int32`;`ext:int32`;`rb:int32`] in
  let off k = vsubst[mk_small_numeral k,`k:num`] `word_add work (word k):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let layout = ASM_REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "init" (MATCH_MP (SPEC_ALL init) h) THEN
    LABEL_TAC "matrix" (MATCH_MP (SPEC_ALL matrix) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (work:int32)` ASSUME_TAC THENL [ASM_MESON_TAC[MLDSA_SIGNING_BUF_ALIGNED];ALL_TAC] THEN
  SUBGOAL_THEN (at `mld_matrix_terminates lanesk lanesl rho`) ASSUME_TAC THENL
   [MATCH_MP_TAC MLD_FIPS204_MATRIX_TERMINATES THEN ASM_REWRITE_TAC[ARITH];ALL_TAC] THEN
  REMOVE_THEN "init" (MP_TAC o SPECL stat) THEN ANTS_TAC THENL [layout;DISCH_THEN(witness "entered")] THEN
  REMOVE_THEN "matrix" (MP_TAC o SPECL [off matoff;off rhooff;`rho:num`;`pc:num`;`work:int32`;at `word(pc+matret):int32`]) THEN
  ANTS_TAC THENL [layout;DISCH_THEN(witness "expanded")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL ([`s0:riscvstate`;`pc:num`] @ imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  REMOVE_THEN "entered" (MP_TAC o SPECL [`e:(32 address_uarch_event)list`;`skl:byte list`;`ml:byte list`;`prel:byte list`;
    `rndl:byte list`;`saved:num->int32`;`ra:int32`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  REMOVE_THEN "expanded" (MP_TAC o SPECL [`read events s1`;`rb:int32`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  (if k=6 then
     MP_TAC(SPECL [`pc:num`;`work:int32`;off(rhooff+128);`read events s2`] matrix_return) THEN ANTS_TAC THENL [layout;ALL_TAC]
   else MP_TAC(SPECL [`pc:num`;`work:int32`;`read events s2`] matrix_return)) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s3" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE(vsubst[n depth,`depth:num`;n(5072-depth),`ofs:num`] `word_sub work (word depth):int32 = word_add (word_sub work (word 5072)) (word ofs)`)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP;APPEND]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
