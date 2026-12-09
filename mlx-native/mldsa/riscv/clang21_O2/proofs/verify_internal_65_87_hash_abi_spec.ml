(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_hash_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_squeeze_cleanup_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_compare_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_wipe_return_spec.ml";;

(* At both levels the signature challenge starts 64 bytes above the
   squeeze destination, followed 64 bytes later by mu and then W1.
   The incoming SP is base+0x7f0; the eleven spills below it contain
   RA, S0, ..., S9 in descending address order. *)
let mldsa_verify_internal_hash_abi name entry finish dstoff rows_len len
    hash squeeze compare wipe_return =
  let num = mk_small_numeral in
  let ctxoff = dstoff + 192 + rows_len in
  let ranges = rand(find_term (fun t ->
    is_comb t && is_comb(rator t) && is_const(rator(rator t)) &&
    fst(dest_const(rator(rator t))) = "ALL" && type_of(rand t) = `:(num#num)list`)
    (concl wipe_return)) in
  let at = vsubst [num entry,`entry:num`;num dstoff,`dstoff:num`;
                   num (dstoff+64),`sigoff:num`;num (dstoff+128),`muoff:num`;
                   num (dstoff+192),`rowsoff:num`;num ctxoff,`ctxoff:num`;
                   num (ctxoff-32),`span:num`;num rows_len,`rows_len:num`;
                   num len,`len:num`;ranges,`ranges:(num#num)list`] in
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let status = at `if !i. i<len ==> c i = shake256 (APPEND mu rows) i
                   then word 0:int32 else word 0xfffffffa` in
  let regs = map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--9) in
  let witness label th =
    X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let layout label args =
    REMOVE_THEN label (MP_TAC o SPECL args) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; DISCH_THEN(witness label)] in
  let resume events th = FIRST_ASSUM(fun h ->
    if is_eq(concl h) && lhs(concl h) = events then MP_TAC(REWRITE_RULE[h] th)
    else failwith "incoming events") in
  let apply label args state =
    USE_THEN label (resume (hd args) o SPECL args) THEN
    REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL] THEN
    RISCV_BIGSTEP_TAC exec state in
  prove(at
   `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp base ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 4 mf /\ aligned 16 sp /\ aligned 16 base /\ aligned 4 ra /\
      ALLPAIRS nonoverlapping
        [word_add sp (word 32),span;word_add sp (word ctxoff),208;word_sub sp (word 320),320]
        [word pc,libmldsa_size;ea,el;word_add base (word 0x7c4),44]
    ==> ?delta. !e mu rows c (cp:int32) (rb:int32) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
      LENGTH mu=64 /\ LENGTH rows=rows_len ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs)
              (rv32im_mldsa_multilevel_O2_image pc (val cp) (val mf) (val rb)) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\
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
            read(memory :> bytes(word_add sp (word muoff),64)) s = num_of_bytelist mu /\
            read(memory :> bytes(word_add sp (word rowsoff),rows_len)) s = num_of_bytelist rows /\
            (!i. i<len ==> read(memory :> bytes8(word_add (word_add sp (word sigoff)) (word i))) s = c i) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = ra /\ read RA s = ra /\ read SP s = word_add base (word 0x7f0) /\
            read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
            read S4 s = r4 /\ read S5 s = r5 /\ read S6 s = r6 /\ read S7 s = r7 /\
            read S8 s = r8 /\ read S9 s = r9 /\
            C_RETURN s = (if !i. i<len ==> c i = shake256 (APPEND mu rows) i
                          then word 0 else word 0xfffffffa) /\
            ALL (\(off,n). read(memory :> bytes(word_add sp (word off),n)) s = 0) ranges /\
            read(memory :> bytes(word_add sp (word ctxoff),208)) s = 0 /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta
              [word_add sp (word 32),span;word_add sp (word ctxoff),208;word_sub sp (word 320),320;
               word_add base (word 0x7c4),44;ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4]
              [word_add sp (word 32),span;word_add sp (word ctxoff),208;word_sub sp (word 320),320])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),span);memory :> bytes(word_add sp (word ctxoff),208);
                   memory :> bytes(word_sub sp (word 320),320)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "hash" (MATCH_MP (SPEC_ALL hash) h) THEN
    LABEL_TAC "squeeze" (MATCH_MP (SPEC_ALL squeeze) h) THEN
    LABEL_TAC "return" (MATCH_MP (SPEC_ALL wipe_return) h)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  layout "hash" [`pc:num`;`sp:int32`] THEN layout "squeeze" [`pc:num`;`sp:int32`] THEN
  layout "return" [`pc:num`;`sp:int32`;`base:int32`;`ra:int32`] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  apply "hash" [`read events s0`;`num_of_bytelist mu`;`num_of_bytelist rows`;`cp:int32`;`rb:int32`] "s1" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
  USE_THEN "squeeze" (resume `read events s1` o SPECL
    [`read events s1`;`mu:byte list`;`rows:byte list`;`c:num->byte`;`cp:int32`;`rb:int32`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN
  resume `read events s2` (SPECL [`read events s2`;`pc:num`;`sp:int32`;
    at `word_add sp (word sigoff):int32`;at `word_add sp (word dstoff):int32`;
    `c:num->byte`;`shake256 (APPEND mu rows)`] compare) THEN
  REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s3" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s3:riscvstate` THEN
  apply "return" ([`read events s3`;status] @ regs @ [`val(cp:int32)`;`val(rb:int32)`]) "s4" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_HASH_AND_ABI_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_abi "verify_internal_65_hash_abi" 0xf800 0xfacc 0x9820 768 48
    MLDSA_VERIFY_INTERNAL_65_HASH_FINALIZE MLDSA_VERIFY_INTERNAL_65_SQUEEZE_CLEAR
    MLDSA_VERIFY_INTERNAL_65_CHALLENGE_COMPARE MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN);;

let MLDSA_VERIFY_INTERNAL_87_HASH_AND_ABI_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_hash_abi "verify_internal_87_hash_abi" 0x1410c 0x143d4 0x10820 1024 64
    MLDSA_VERIFY_INTERNAL_87_HASH_FINALIZE MLDSA_VERIFY_INTERNAL_87_SQUEEZE_CLEAR
    MLDSA_VERIFY_INTERNAL_87_CHALLENGE_COMPARE MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN);;
