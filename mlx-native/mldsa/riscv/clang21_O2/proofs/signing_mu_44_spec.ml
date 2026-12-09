(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mu_call_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

let MLDSA_SIGNING_PREFIX_VALUE_STMT =
 `!k z. k <= LENGTH z ==>
    num_of_bytelist(mldsa_slice 0 k z) = num_of_bytelist z MOD 2 EXP (8*k)`;;

let MLDSA_SIGNING_PREFIX_VALUE = assume_spec MLDSA_SIGNING_PREFIX_VALUE_STMT;;

(* Start after the key unpacker. Both inputs to the dispatch return to
   a0ac with mu at dst. The nonzero-ext path copies only the first 64
   bytes, even when the caller's message buffer is larger. *)
let mldsa_signing_mu name entry finish depth mureg select hash =
  let n=mk_small_numeral in
  let at=vsubst[n depth,`depth:num`;n entry,`entry:num`;n finish,`finish:num`;n(entry+24),`copyret:num`;mureg,`mureg:(riscvstate,int32)component`] in
  prove (at `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   !pc sp dst tr pre k m n ext rb.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mf /\ aligned 4 mc /\ n < 2 EXP 32 /\ k < 2 EXP 32 /\
    (~(ext = word 0:int32) ==> 64 <= n /\ nonoverlapping (dst,64) (m,64)) /\
    ALLPAIRS nonoverlapping [word_sub sp (word depth),depth] [tr,64;pre,k;m,n;dst,64] /\
    ALLPAIRS nonoverlapping [dst,64;word_sub sp (word depth),depth] [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e x y z. LENGTH x = 64 /\ LENGTH y = k /\ LENGTH z = n ==>
      ensures riscv
       (\s. ALL (\(a,b). bytes_loaded s a b)
                  (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read S11 s = ext /\
            read mureg s = dst /\ read S10 s = tr /\ read S9 s = pre /\ read S8 s = word k /\
            read S6 s = m /\ read S7 s = word n /\
            read(memory :> bytes(tr,64)) s = num_of_bytelist x /\
            read(memory :> bytes(pre,k)) s = num_of_bytelist y /\
            read(memory :> bytes(m,n)) s = num_of_bytelist z /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ read(memory :> bytes(dst,64)) s =
             num_of_bytelist(if ext = word 0 then mldsa_h (APPEND x (APPEND y z)) 64
                             else mldsa_slice 0 64 z) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [dst,64;tr,64;pre,k;m,n;word_sub sp (word depth),depth;
                                      word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                                     [dst,64;word_sub sp (word depth),depth])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_sub sp (word depth),depth)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let simulate = META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    MP_TAC(SPECL [`pc:num`;`ext:int32`;`dst:int32`;`tr:int32`;`pre:int32`;`word k:int32`;
      `m:int32`;`word n:int32`;`e:(32 address_uarch_event)list`] select) THEN
    ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS] THEN RISCV_BIGSTEP_TAC exec "s1" in
  let finish = ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "hash" (MATCH_MP (SPEC_ALL hash) (CONJUNCT1 h)) THEN
    witness "copy" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) (CONJUNCT2 h))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ext:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [REMOVE_THEN "hash" (MP_TAC o SPECL [`dst:int32`;`tr:int32`;`64`;`pre:int32`;`k:num`;`m:int32`;`n:num`;
      `pc:num`;`mc:int32`;`rb:int32`;`sp:int32`;at `word(pc+finish):int32`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN ALIGNED_WORD_EXTENDED_TAC;
      DISCH_THEN(witness "hashed")] THEN
    simulate THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    REMOVE_THEN "hashed" (MP_TAC o SPECL [`read events s1`;`x:byte list`;`y:byte list`;`z:byte list`]) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s2" THEN finish;
    SUBGOAL_THEN `64 <= n /\ nonoverlapping (dst:int32,64) (m,64)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    simulate THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    SUBGOAL_THEN `read(memory :> bytes(m,64)) s1 = num_of_bytelist(mldsa_slice 0 64 z)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:int32`;`n:num`;`64`;`read memory (s1:riscvstate)`] READ_BYTES_MOD) THEN
      ASM_SIMP_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `64<=n ==> MIN n 64=64`;MLDSA_SIGNING_PREFIX_VALUE];
      ALL_TAC] THEN
    MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;`pc:num`;`dst:int32`;`m:int32`;`word 64:int32`;
      `num_of_bytelist(mldsa_slice 0 64 z)`;at `word(pc+copyret):int32`] 2 THEN
    RV32_IMAGE_STEPS_TAC exec [3] THEN finish]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU  = assuming_proofs (fun () ->
  mldsa_signing_mu "signature_mu" 0xa068 0xa0ac 576 `S3`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU_CALL MLDSA_NATIVE_H44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
