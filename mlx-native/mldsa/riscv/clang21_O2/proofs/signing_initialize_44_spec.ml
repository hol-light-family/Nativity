(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_enter_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_44_full_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_mu_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_seed_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

let MLDSA_SIGNING_LIST_BYTES_STMT =
 `!a n xs s:riscvstate. LENGTH xs = n /\ read(memory :> bytes(a,n)) s = num_of_bytelist xs
    ==> !j. j<n ==> read(memory :> bytes8(word_add a (word j))) s = EL j xs`;;

let MLDSA_SIGNING_LIST_BYTES = assume_spec MLDSA_SIGNING_LIST_BYTES_STMT;;

(* At the matrix call, rho is public. The signing key, transformed
   polynomials, mu, and rho'' only occur in functional postconditions.
   The xor/Keccak, memcpy and NTT executions have already returned. *)
let mldsa_signing_entry_to_matrix exec entry localoff matpc matret ~lanes:(l,k) ~depth
    ~saved_mu ~s4val ~s8val unpack_call unpack mu mask =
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
    [n entry,`entry:num`;n localoff,`localoff:num`;n matpc,`matpc:num`;n matret,`matret:num`;
     n matoff,`matoff:num`;n rhooff,`rhooff:num`;n(rhooff+128),`muoff:num`;n(rhooff+192),`seedoff:num`;
     n(rhooff+256),`workbytes:num`;n t0off,`t0off:num`;n s1off,`s1off:num`;n depth,`depth:num`;
     n l,`lanesl:num`;n k,`lanesk:num`;n(256*l),`lwords:num`;n(256*k),`kwords:num`;
     n sigbytes,`sigbytes:num`;n skbytes,`skbytes:num`;n stride,`stride:num`;
     etaunpack,mk_var("etaunpack",type_of etaunpack);saved_mu,`mureg:(riscvstate,int32)component`;
     s4val,`s4val:int32->int32->int32`;s8val,`s8val:int32->num->int32`] tm))) in
  prove
 (at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !pc restore work sig m n pre k coins sk ext rb.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\ aligned 16 restore /\
    word_and (word_sub restore (word localoff)) (word 4294967264) = work /\
    aligned 4 mc /\ aligned 4 mf /\ n < 2 EXP 32 /\ k < 2 EXP 32 /\ (~(ext = word 0:int32) ==> 64 <= n) /\
    PAIRWISE nonoverlapping [word_sub work (word depth),depth;work,workbytes;word_add restore (word 1980),52] /\
    ALLPAIRS nonoverlapping [word_sub work (word depth),depth;work,workbytes;word_add restore (word 1980),52]
                            [sig,sigbytes;m,n;pre,k;coins,32;sk,skbytes;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e skl ml prel rndl saved ra.
        LENGTH skl = skbytes /\ LENGTH ml = n /\ LENGTH prel = k /\ LENGTH rndl = 32 ==>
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
        (\s. read PC s = word(pc+matpc) /\ read RA s = word(pc+matret) /\ read SP s = work /\
             C_ARGUMENTS [word_add work (word matoff);word_add work (word rhooff)] s /\
             read S0 s = word_add restore (word 2032) /\ read S1 s = sig /\ read S2 s = word_add work (word matoff) /\
             read mureg s = word_add work (word muoff) /\ read S4 s = (s4val work coins:int32) /\
             read S8 s = (s8val work k:int32) /\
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
             memaccess_inbounds delta [work,workbytes;word_sub work (word depth),depth;word_add restore (word 1980),52;
                        m,n;pre,k;coins,32;sk,skbytes;word(pc + rodata_mld_zetas),1024;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                        word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                       [work,workbytes;word_sub work (word depth),depth;word_add restore (word 1980),52])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
         MAYCHANGE [memory :> bytes(work,workbytes);memory :> bytes(word_sub work (word depth),depth);
                    memory :> bytes(word_add restore (word 1980),52)])`,
  let off k = vsubst[mk_small_numeral k,`k:num`] `word_add work (word k):int32` in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let layout = ASM_REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let choose name args = REMOVE_THEN name (MP_TAC o SPECL args) THEN ANTS_TAC THENL [layout;DISCH_THEN(witness name)] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "unpack" (MATCH_MP (SPEC_ALL unpack) (CONJUNCT1 h)) THEN
    LABEL_TAC "mu" (MATCH_MP (SPEC_ALL mu) (CONJ (CONJUNCT2 h) (CONJUNCT1 h))) THEN
    LABEL_TAC "mask" (MATCH_MP (SPEC_ALL mask) (CONJUNCT2 h))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (work:int32)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MLDSA_SIGNING_BUF_ALIGNED];ALL_TAC] THEN
  choose "unpack" [`pc:num`;`work:int32`;off rhooff;off(rhooff+32);off(rhooff+96);off t0off;off s1off;off 0x20;
    `sk:int32`;`val(mf:int32)`;`val(rb:int32)`;vsubst[n(entry+196),`a:num`] `word(pc+a):int32`] THEN
  REMOVE_THEN "mu" (MP_TAC o SPECL [`pc:num`;`work:int32`;off(rhooff+128);off(rhooff+32);`pre:int32`;`k:num`;
        `m:int32`;`n:num`;`ext:int32`;`rb:int32`]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    TRY(DISCH_TAC THEN SUBGOAL_THEN `64 <= n` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[]] THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
    DISCH_THEN(witness "mu")] THEN
  choose "mask" [`pc:num`;`work:int32`;`coins:int32`;`mc:int32`;`rb:int32`] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL ([`s0:riscvstate`;`pc:num`] @ imports)
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  MP_TAC(SPECL [`pc:num`;`restore:int32`;`work:int32`;`sig:int32`;`m:int32`;`word n:int32`;`pre:int32`;`word k:int32`;
       `coins:int32`;`sk:int32`;`ext:int32`;`saved:num->int32`;`ra:int32`;`e:(32 address_uarch_event)list`]
       unpack_call) THEN
  ANTS_TAC THENL [layout;ALL_TAC] THEN ASM_REWRITE_TAC[C_ARGUMENTS] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  MP_TAC(SPECL [`sk:int32`;n skbytes;`skl:byte list`;`s1:riscvstate`] MLDSA_SIGNING_LIST_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "unpack" (MP_TAC o SPECL [`read events s1`;`\j. EL j (skl:byte list)`]) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
  REMOVE_THEN "mu" (MP_TAC o SPECL [`read events s2`;`mldsa_slice 64 64 skl`;`prel:byte list`;`ml:byte list`]) THEN
  ASM_REWRITE_TAC[mldsa_slice;LENGTH_LIST_OF_SEQ;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s3" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
  REMOVE_THEN "mask" (MP_TAC o SPECL [`read events s3`;`\j. EL (32+j) (skl:byte list)`;`num_of_bytelist(rndl:byte list)`;
                                      `num_of_bytelist(rv32_mldsa_mu ext skl ml prel)`]) THEN
  ASM_REWRITE_TAC[rv32_mldsa_mu;mldsa_slice;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s4" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE(vsubst[n depth,`depth:num`;n(depth-96),`ofs:num`] `word_sub work (word 96):int32 = word_add (word_sub work (word depth)) (word ofs)`);
    WORD_RULE(vsubst[n depth,`depth:num`;n(depth-320),`ofs:num`] `word_sub work (word 320):int32 = word_add (word_sub work (word depth)) (word ofs)`)]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[rv32_mldsa_mu;mldsa_slice] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_entry_to_matrix MLDSA_SIGN44_ENTER_EXEC
    (layout "mldsa44_signature_internal") 0xa490
    (layout "mldsa44_polyvec_matrix_expand_eager") 0xa1b8 ~lanes:(4,4) ~depth:576
    ~saved_mu:`S3` ~s4val:`\work (coins:int32). word_add work (word 0x70e0):int32`
    ~s8val:`\work (k:num). word_add work (word 0xac3c):int32`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_UNPACK_CALL MLDSA_NATIVE_UNPACK_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL);;
