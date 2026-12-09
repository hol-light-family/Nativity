(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_middle_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_hash_abi_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

let mldsa_verify_internal_after_mu k l omega tau len entry finish middle hash wipe =
  let zoff = 0x820 + 1024 * (k*l+1) in
  let dst = zoff + 1024*l and outlen = 128*k in
  let packed = dst+192 in
  let at = vsubst (map (fun (x,t) -> mk_small_numeral x,t)
    [k,`k:num`;l,`l:num`;omega,`omega:num`;tau,`tau:num`;len,`len:num`;
     zoff,`zoff:num`;256*l,`zcount:num`;32+320*k,`pklen:num`;
     len+640*l,`hintoff:num`;omega+k,`hintlen:num`;dst+64,`sigoff:num`;
     dst+128,`muoff:num`;packed,`packed:num`;outlen,`outlen:num`;
     outlen+64,`total:num`;packed+outlen+208-32,`span:num`;entry,`entry:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_after_mu_" ^ string_of_int k) (entry,finish) in
  let rho = `num_of_bytelist(list_of_seq (key:num->byte) 32)`
  and challenge = at `num_of_bytelist(list_of_seq (c:num->byte) len)` in
  let good = at `!i. i<k ==> mld_unpack_hints_ret omega k (hb:num->byte) i = word 0` in
  let rows = at `mld_polyvec_pack 128 mld_polyw1_pack_32
    (mld_polyvec (mld_verify_w1 l mld_poly_use_hint_32 (num_of_bytelist(list_of_seq key 32))
       (mld_polyvec_map mld_poly_ntt z)
       (mld_poly_ntt (mld_poly_challenge tau len (num_of_bytelist(list_of_seq c len)))) key omega hb))` in
  let rowbytes = list_mk_icomb "list_of_seq" [rows;mk_small_numeral outlen] in
  let scale = ARITH_RULE `256 EXP 64 = 2 EXP 512` in
  let shake = REWRITE_RULE[BYTELIST_OF_NUM_OF_BYTELIST;EXP_MULT;
      ARITH_RULE `2 EXP 8=256`;NUM_OF_BYTELIST_BOUND]
     (SPECL [`LENGTH(xs:byte list)`;`num_of_bytelist xs`] MLD_FIPS204_SHAKE256_BYTE) in
  let digest = prove(at
   `!mu w. mu<2 EXP 512 ==>
      shake256 (APPEND (bytelist_of_num 64 mu) (list_of_seq w outlen)) =
      mld_shake256_byte total (mu + 2 EXP 512 * num_of_bytelist(list_of_seq w outlen))`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM shake] THEN
    ASM_SIMP_TAC[LENGTH_APPEND;NUM_OF_BYTELIST_APPEND;LENGTH_BYTELIST_OF_NUM;
      LENGTH_LIST_OF_SEQ;REWRITE_RULE[scale] (SPEC `64` NUM_OF_BYTELIST_OF_NUM_EQ);
      scale;ARITH_RULE `8*64=512`;ARITH_RULE(at `64+outlen=total`)]) in
  prove(at
   `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp base ra pk sig key z c hb (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 16 base /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates k l (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates tau len (num_of_bytelist(list_of_seq c len)) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 32),span]
      [word pc,libmldsa_size;pk,pklen;word_add sig (word hintoff),hintlen;ea,el;word_add base (word 0x7c4),44]
    ==> ?delta. !e mu r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
    ensures riscv
     (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
          read PC s = word(pc+entry) /\ read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\
          read S1 s = word 0xfffffffa /\ read S2 s = pk /\ read S3 s = sig /\
          read(memory :> bytes32(word_add base (word 0x7ec))) s = ra /\
          read(memory :> bytes32(word_add base (word 0x7e8))) s = r0 /\
          read(memory :> bytes32(word_add base (word 0x7e4))) s = r1 /\
          read(memory :> bytes32(word_add base (word 0x7e0))) s = r2 /\
          read(memory :> bytes32(word_add base (word 0x7dc))) s = r3 /\
          read(memory :> bytes32(word_add base (word 0x7d8))) s = r4 /\
          read(memory :> bytes32(word_add base (word 0x7d4))) s = r5 /\
          read(memory :> bytes32(word_add base (word 0x7d0))) s = r6 /\
          read(memory :> bytes32(word_add base (word 0x7cc))) s = r7 /\
          read(memory :> bytes32(word_add base (word 0x7c8))) s = r8 /\
          read(memory :> bytes32(word_add base (word 0x7c4))) s = r9 /\
          (!i. i<zcount ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = z i) /\
          (!j. j<pklen ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
          (!j. j<hintlen ==> read(memory :> bytes8(word_add sig (word(hintoff+j)))) s = hb j) /\
          read(memory :> bytes(word_add sp (word sigoff),len)) s = num_of_bytelist(list_of_seq c len) /\
          read(memory :> bytes(word_add sp (word muoff),64)) s = mu /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. let rows = mld_polyvec_pack 128 mld_polyw1_pack_32
            (mld_polyvec (mld_verify_w1 l mld_poly_use_hint_32 (num_of_bytelist(list_of_seq key 32))
               (mld_polyvec_map mld_poly_ntt z)
               (mld_poly_ntt (mld_poly_challenge tau len (num_of_bytelist(list_of_seq c len)))) key omega hb)) in
          read PC s = ra /\ read RA s = ra /\ read SP s = word_add base (word 0x7f0) /\
          read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
          read S4 s = r4 /\ read S5 s = r5 /\ read S6 s = r6 /\ read S7 s = r7 /\
          read S8 s = r8 /\ read S9 s = r9 /\
          C_RETURN s = (if (!i. i<k ==> mld_unpack_hints_ret omega k hb i = word 0) /\
                            (!i. i<len ==> c i = mld_shake256_byte total
                                (mu + 2 EXP 512 * num_of_bytelist(list_of_seq rows outlen)) i)
                        then word 0 else word 0xfffffffa) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 5072),5072;word_add sp (word 32),span;word_add base (word 0x7c4),44;
             pk,pklen;word_add sig (word hintoff),hintlen;ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;
             word(pc + got_memset),4;word(pc + got_memcpy),4]
            [word_sub sp (word 5072),5072;word_add sp (word 32),span])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);memory :> bytes(word_add sp (word 32),span)])`,
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let regs = map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--9) in
  let ft = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] and pcsp = [`pc:num`;`sp:int32`] in
  let fill = ASSUME `memset_full_contract mf ea el ev`
  and copy = ASSUME `memcpy_full_contract mc ea el ev` in
  let pick label th = MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN(X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let apply label events args state =
    REMOVE_THEN label (fun th -> FIRST_ASSUM(fun old ->
      if is_eq(concl old) && lhs(concl old) = events then
        MP_TAC(REWRITE_RULE[old] (SPECL (events::args) th)) else failwith "incoming events")) THEN
    ASM_REWRITE_TAC(C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::LET_DEF::LET_END_DEF::
                    LENGTH_BYTELIST_OF_NUM::LENGTH_LIST_OF_SEQ::norm) THEN
    RISCV_BIGSTEP_TAC exec state THEN RULE_ASSUM_TAC(REWRITE_RULE norm) in
  let finish_path valid =
    ASSUME_TAC (if valid then EQT_INTRO (ASSUME good) else EQF_INTRO (ASSUME (mk_neg good))) THEN
    pick "exit" (SPECL (pcsp @ [`base:int32`;`ra:int32`])
      (MATCH_MP (SPECL ft (if valid then hash else wipe)) fill)) THEN
    EXISTS_TAC `APPEND (exit:(32 address_uarch_event)list) mid` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_RETURN;LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN `read(memory :> bytes(pk,32)) s0 = num_of_bytelist(list_of_seq key 32)` ASSUME_TAC THENL
     [REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] THEN ASM_SIMP_TAC[ARITH_RULE(at `j<32 ==> j<pklen`)];ALL_TAC] THEN
    apply "mid" `read events s0` [] "s1" THEN
    SUBGOAL_THEN `ALL (\(a,b). bytes_loaded s1 a b) (rv32im_mldsa_multilevel_O2_image pc
       (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))` ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    (if valid then
       SUBGOAL_THEN `mu < 2 EXP 512` ASSUME_TAC THENL
        [MP_TAC(ISPECL [at `word_add sp (word muoff):int32`;`64`;`read memory (s1:riscvstate)`] READ_BYTES_BOUND) THEN
         ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*64=512`];ALL_TAC] THEN
       SUBGOAL_THEN `num_of_bytelist(bytelist_of_num 64 mu) = mu` ASSUME_TAC THENL
        [ASM_SIMP_TAC[NUM_OF_BYTELIST_OF_NUM_EQ;scale];ALL_TAC] THEN
       SUBGOAL_THEN (vsubst[rowbytes,`bs:byte list`] (at
          `read(memory :> bytes(word_add sp (word packed),outlen)) s1 = num_of_bytelist bs`)) ASSUME_TAC THENL
        [REWRITE_TAC(MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8::norm) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
       MP_TAC(SPECL [at `word_add sp (word sigoff):int32`;mk_small_numeral len;`c:num->byte`;`s1:riscvstate`]
         MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8) THEN ASM_REWRITE_TAC norm THEN DISCH_TAC THEN
       ASSUME_TAC(MATCH_MP (SPECL [`mu:num`;rows] digest) (ASSUME `mu < 2 EXP 512`)) THEN
       apply "exit" `read events s1` ([`bytelist_of_num 64 mu`;rowbytes;`c:num->byte`;`mc:int32`;`mr:int32`] @ regs) "s2"
     else apply "exit" `read events s1`
       ([`word 0xfffffffa:int32`] @ regs @ [`val(mc:int32)`;`val(mr:int32)`]) "s2") THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
      `word_sub sp (word 320):int32 = word_add (word_sub sp (word 5072)) (word 4752)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(APPEND::GSYM APPEND_ASSOC::norm) THEN
    REPEAT CONJ_TAC THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN MONOTONE_MAYCHANGE_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  pick "mid" (SPECL (pcsp @ [`pk:int32`;`sig:int32`;rho;`key:num->byte`;`z:num->int32`;challenge;`hb:num->byte`;`mr:int32`])
    (MATCH_MP (SPECL (`mc:int32`::ft) middle) (CONJ copy fill))) THEN
  ASM_CASES_TAC good THENL [finish_path true;finish_path false]);;

let MLDSA_VERIFY_INTERNAL_65_AFTER_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_after_mu 6 5 55 49 48 0xf6b0 0xfacc
    MLDSA_VERIFY_INTERNAL_65_MIDDLE MLDSA_VERIFY_INTERNAL_65_HASH_AND_ABI_RETURN MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN);;

let MLDSA_VERIFY_INTERNAL_87_AFTER_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_after_mu 8 7 75 60 64 0x13fbc 0x143d4
    MLDSA_VERIFY_INTERNAL_87_MIDDLE MLDSA_VERIFY_INTERNAL_87_HASH_AND_ABI_RETURN MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN);;
