(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_result_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_after_mu_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_mu_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_extmu_spec.ml";;

(* Both exits of ENTRY_AND_DECODE_Z have S1 = -6 and the same spill
   layout. Only the successful norm test enters the mu computation. *)
let mldsa_verify_internal_large_body k l omega tau len norm_bound mu_pc reject_pc finish
    msg_depth ok_def mu_def result message_mu ext_mu after_mu wipe =
  let zoff = 0x820 + 1024*(k*l+1) in
  let dst = zoff + 1024*l and hintoff = len + 640*l in
  let num = mk_small_numeral in
  let defined th = fst(strip_comb(lhs(snd(strip_forall(concl th))))) in
  let at = vsubst
    ([defined ok_def,`verify_ok:(num->byte)->(num->byte)->num->bool`;
      defined mu_def,`verify_mu:int32->(num->byte)->byte list->byte list->num->num`] @
     map (fun (n,t) -> num n,t)
      [k,`k:num`;l,`l:num`;tau,`tau:num`;len,`len:num`;norm_bound,`bound:num`;
       32+320*k,`pklen:num`;hintoff,`hintoff:num`;omega+k,`hintlen:num`;
       hintoff+omega+k,`siglen:num`;256*l,`zcount:num`;zoff,`zoff:num`;
       dst+64,`sigoff:num`;dst+192+128*k+208-32,`span:num`;
       mu_pc,`mupc:num`;reject_pc,`rejectpc:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_body_" ^ string_of_int k) (mu_pc,finish) in
  let z = at `mld_polyvec_unpack 640 mld_polyz_unpack_19 (\j. (sg:num->byte)(len+j))` in
  let norm_ok = vsubst [z,`z:num->int32`] (at `mld_polyvec_chknorm l z (word bound) = word 0`) in
  let ordinary = `(ext:int32) = word 0` in
  let keybytes = at `list_of_seq (key:num->byte) pklen` in
  let hb = at `\j. (sg:num->byte)(hintoff+j)` in
  let msg_digest = at
    `num_of_bytelist(mldsa_h (APPEND (mldsa_h (list_of_seq key pklen) 64) (APPEND p m)) 64)` in
  let model = REWRITE_RULE[LET_DEF;LET_END_DEF] result in
  let regs = map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--9) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let scratch = WORD_RULE(vsubst [num msg_depth,`n:num`;num(5072-msg_depth),`d:num`]
    `word_sub sp (word n):int32 = word_add (word_sub sp (word 5072)) (word d)`) in
  let stmt = at
   `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp base ra pk sig msg pre ext (key:num->byte) (sg:num->byte)
      (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 16 base /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates k l (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates tau len (num_of_bytelist(list_of_seq sg len)) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 32),span]
      [word pc,libmldsa_size;pk,pklen;sig,siglen;ea,el;word_add base (word 0x7c4),44;
       pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
    ensures riscv
     (\s. let z = mld_polyvec_unpack 640 mld_polyz_unpack_19 (\j. sg(len+j)) in
          ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
          read PC s = word(if ~(mld_polyvec_chknorm l z (word bound) = word 0)
                           then pc+rejectpc else pc+mupc) /\
          read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\ read S1 s = word 0xfffffffa /\
          read S2 s = pk /\ read S3 s = sig /\ read S4 s = msg /\ read S5 s = word(LENGTH m) /\
          read S6 s = word(LENGTH p) /\ read S7 s = pre /\ read S8 s = ext /\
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
          read(memory :> bytes(word_add sp (word sigoff),len)) s = num_of_bytelist(list_of_seq sg len) /\
          (!j. j<pklen ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
          (!j. j<siglen ==> read(memory :> bytes8(word_add sig (word j))) s = sg j) /\
          (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
           else read(memory :> bytes(msg,64)) s = external_mu) /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read RA s = ra /\ read SP s = word_add base (word 0x7f0) /\
          read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
          read S4 s = r4 /\ read S5 s = r5 /\ read S6 s = r6 /\ read S7 s = r7 /\
          read S8 s = r8 /\ read S9 s = r9 /\
          C_RETURN s = (if (verify_ok:(num->byte)->(num->byte)->num->bool) sg key
                            ((verify_mu:int32->(num->byte)->byte list->byte list->num->num)
                             ext key p m external_mu)
                        then word 0 else word 0xfffffffa) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 5072),5072;word_add sp (word 32),span;word_add base (word 0x7c4),44;
             pk,pklen;sig,siglen;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
             ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
            [word_sub sp (word 5072),5072;word_add sp (word 32),span])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);memory :> bytes(word_add sp (word 32),span)])` in
  let () =
    if frees stmt <> [] || type_vars_in_term stmt <> [] then
      failwith ("Open verifier body statement for " ^ name_of (defined ok_def)) in
  prove(stmt,
  let pcsp = [`pc:num`;`sp:int32`] and ft = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let fill = ASSUME `memset_full_contract mf ea el ev` and copy = ASSUME `memcpy_full_contract mc ea el ev` in
  let pick label args th =
    MP_TAC(SPECL args th) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let apply label events args next =
    REMOVE_THEN label (fun th -> FIRST_ASSUM(fun old ->
      if is_eq(concl old) && lhs(concl old)=events then
        MP_TAC(REWRITE_RULE[old] (SPECL (events::args) th)) else failwith "entering events")) THEN
    ASM_REWRITE_TAC(C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::LENGTH_LIST_OF_SEQ::LET_DEF::LET_END_DEF::norm) THEN
    RISCV_BIGSTEP_TAC exec next THEN RULE_ASSUM_TAC(REWRITE_RULE norm) in
  let start trace =
    EXISTS_TAC trace THEN REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN
    ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] in
  let complete =
    RULE_ASSUM_TAC(REWRITE_RULE[scratch]) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(model::mu_def::APPEND::GSYM APPEND_ASSOC::norm) THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    MONOTONE_MAYCHANGE_TAC in
  let retargs = pcsp @ [`base:int32`;`ra:int32`] in
  let accepted internal_mu =
    let mode = if internal_mu then ordinary else mk_neg ordinary in
    RULE_ASSUM_TAC(fun th -> if concl th=mode then th else REWRITE_RULE[ASSUME mode] th) THEN
    (if internal_mu then
       pick "mutrace" (pcsp @ [`pk:int32`;`pre:int32`;`LENGTH(p:byte list)`;`msg:int32`;
         `LENGTH(m:byte list)`;`mc:int32`;`mr:int32`]) (MATCH_MP (SPECL ft message_mu) fill)
     else pick "mutrace" (pcsp @ [`msg:int32`]) (MATCH_MP
       (SPECL [`mc:int32`;`ea:int32`;`el:num`;`ev:num`] ext_mu) copy)) THEN
    pick "tail" (retargs @ [`pk:int32`;`sig:int32`;`key:num->byte`;z;`sg:num->byte`;hb;`mr:int32`])
      (MATCH_MP (SPECL (`mc:int32`::ft) after_mu) (CONJ copy fill)) THEN
    start `APPEND (tail:(32 address_uarch_event)list) mutrace` THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    (if internal_mu then
       SUBGOAL_THEN (at `read(memory :> bytes(pk,pklen)) s0 = num_of_bytelist(list_of_seq key pklen)`)
         ASSUME_TAC THENL [ASM_REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8];ALL_TAC] THEN
       apply "mutrace" `read events s0` [keybytes;`p:byte list`;`m:byte list`] "s1"
     else apply "mutrace" `read events s0`
       [`ext:int32`;`external_mu:num`;`val(mf:int32)`;`val(mr:int32)`] "s1") THEN
    SUBGOAL_THEN `ALL (\(a,b). bytes_loaded s1 a b) (rv32im_mldsa_multilevel_O2_image pc
       (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))` ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN (at `!j. j<hintlen ==> read(memory :> bytes8(word_add sig (word(hintoff+j)))) s1 =
                               (sg:num->byte)(hintoff+j)`) ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE(at `j<hintlen ==> hintoff+j<siglen`)];ALL_TAC] THEN
    apply "tail" `read events s1` ((if internal_mu then msg_digest else `external_mu:num`)::regs) "s2" THEN
    complete in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC norm_ok THENL
   [ASM_CASES_TAC ordinary THENL [accepted true;accepted false];
    pick "tail" retargs (MATCH_MP (SPECL ft wipe) fill) THEN
    start `tail:(32 address_uarch_event)list` THEN
    apply "tail" `read events s0` ([`word 0xfffffffa:int32`] @ regs @ [`val(mc:int32)`;`val(mr:int32)`]) "s1" THEN
    complete]);;

let MLDSA_VERIFY_INTERNAL_65_BODY  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_body 6 5 55 49 48 524092 0xf5a4 0xf948 0xfacc 576
    mldsa_verify65_ok mldsa_verify65_mu MLDSA_VERIFY65_RESULT
    MLDSA_VERIFY_INTERNAL_65_MESSAGE_MU MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU
    MLDSA_VERIFY_INTERNAL_65_AFTER_MU MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN);;

let MLDSA_VERIFY_INTERNAL_87_BODY  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_body 8 7 75 60 64 524168 0x13eb0 0x14254 0x143d4 560
    mldsa_verify87_ok mldsa_verify87_mu MLDSA_VERIFY87_RESULT
    MLDSA_VERIFY_INTERNAL_87_MESSAGE_MU MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU
    MLDSA_VERIFY_INTERNAL_87_AFTER_MU MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN);;
