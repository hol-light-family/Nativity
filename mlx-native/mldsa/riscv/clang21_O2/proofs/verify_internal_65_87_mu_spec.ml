(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_pk_hash_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_mu_hash_spec.ml";;

(* When ext = 0, hash the public key and then hash its 64-byte digest
   followed by the prefix and message. The prefix or message may be empty. *)
let mldsa_verify_internal_message_mu name entry finish tr_offset dst_offset
    key_length depth hash_pk hash_mu =
  let num = mk_small_numeral in
  let inst = vsubst [num entry,`entry:num`;num finish,`finish:num`;
                     num tr_offset,`tr_offset:num`;num dst_offset,`dst_offset:num`;
                     num key_length,`key_length:num`;num depth,`depth:num`] in
  let scratch = WORD_RULE (vsubst [num (depth-320),`padding:num`]
    (inst `word_sub sp (word 320):int32 =
           word_add (word_sub sp (word depth)) (word padding)`)) in
  prove (inst `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk prefix n message m (cp:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ n<2 EXP 32 /\ m<2 EXP 32 /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 0x820),208;word_add sp (word tr_offset),64;
       word_add sp (word dst_offset),64;word_sub sp (word depth),depth]
      [pk,key_length;prefix,n;message,m;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e pubkey p msg. LENGTH pubkey=key_length /\ LENGTH p=n /\ LENGTH msg=m ==>
     ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mldsa_multilevel_O2_image pc (val cp) (val mf) (val rb)) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read S8 s = word 0 /\ read S2 s = pk /\
           read S7 s = prefix /\ read S6 s = word n /\ read S4 s = message /\ read S5 s = word m /\
           read(memory :> bytes(pk,key_length)) s = num_of_bytelist pubkey /\
           read(memory :> bytes(prefix,n)) s = num_of_bytelist p /\
           read(memory :> bytes(message,m)) s = num_of_bytelist msg /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = word(pc+finish) /\ read SP s = sp /\
           read(memory :> bytes(word_add sp (word dst_offset),64)) s =
             num_of_bytelist(mldsa_h (APPEND (mldsa_h pubkey 64) (APPEND p msg)) 64) /\
           read(memory :> bytes(word_add sp (word tr_offset),64)) s = 0 /\
           read(memory :> bytes(word_add sp (word 0x820),208)) s = 0 /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [pk,key_length;prefix,n;message,m;word_add sp (word 0x820),208;
             word_add sp (word tr_offset),64;word_add sp (word dst_offset),64;word_sub sp (word depth),depth;
             word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x820),208;word_add sp (word tr_offset),64;
             word_add sp (word dst_offset),64;word_sub sp (word depth),depth])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S8;S9] ,,
       MAYCHANGE [memory :> bytes(word_add sp (word 0x820),208);memory :> bytes(word_add sp (word tr_offset),64);
                  memory :> bytes(word_add sp (word dst_offset),64);memory :> bytes(word_sub sp (word depth),depth)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let layout th name = MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    DISCH_THEN(witness name)] in
  let trlen = prove(`!b. LENGTH(mldsa_h b 64) = 64`,REWRITE_TAC[mldsa_h;LENGTH_LIST_OF_SEQ]) in
  let apply name args n =
    USE_THEN name (fun th -> FIRST_ASSUM(fun h ->
      if is_eq(concl h) && lhs(concl h) = hd args
      then MP_TAC(REWRITE_RULE[h] (SPECL args th)) else failwith "incoming events")) THEN
    REWRITE_TAC[trlen;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ASM_REWRITE_TAC[] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int n) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "pk" (MATCH_MP (SPEC_ALL hash_pk) h) THEN
    LABEL_TAC "mu" (MATCH_MP (SPEC_ALL hash_mu) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REMOVE_THEN "pk" (fun th -> layout (SPECL [`pc:num`;`sp:int32`;`pk:int32`] th) "pk") THEN
  REMOVE_THEN "mu" (fun th -> layout (SPECL [`pc:num`;`sp:int32`;`prefix:int32`;`n:num`;`message:int32`;
      `m:num`;`cp:int32`;`rb:int32`] th) "mu") THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  apply "pk" [`read events s0`;`pubkey:byte list`;`cp:int32`;`rb:int32`] 1 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  apply "mu" [`read events s1`;`mldsa_h pubkey 64`;`p:byte list`;`msg:byte list`] 2 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[scratch]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_MESSAGE_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_message_mu "verify_internal_65_message_mu"
    0xf5a4 0xf6b0 0x8020 0x98a0 1952 576
    MLDSA_VERIFY_INTERNAL_65_HASH_PK MLDSA_VERIFY_INTERNAL_65_HASH_MU);;

let MLDSA_VERIFY_INTERNAL_87_MESSAGE_MU  = assuming_proofs (fun () ->
  mldsa_verify_internal_message_mu "verify_internal_87_message_mu"
    0x13eb0 0x13fbc 0x108e0 0x108a0 2592 560
    MLDSA_VERIFY_INTERNAL_87_HASH_PK MLDSA_VERIFY_INTERNAL_87_HASH_MU);;
