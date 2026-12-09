(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_SIGNING_LOW16_STMT =
 `!n. n < 65536 ==> word_ushr (word_shl (word n:int32) 16) 16 = word n`;;

let MLDSA_SIGNING_LOW16 = assume_spec MLDSA_SIGNING_LOW16_STMT;;

let MLDSA_SIGN65_NONCE_WORD_STMT =
 `!n. n < mld_max_signing_attempts 5 ==>
     word_ushr (word_shl (word_add (word_shl (word n:int32) 2) (word n)) 16) 16 = word(5*n)`;;

let MLDSA_SIGN65_NONCE_WORD = assume_spec MLDSA_SIGN65_NONCE_WORD_STMT;;

let MLDSA_SIGN87_NONCE_WORD_STMT =
 `!n. n < mld_max_signing_attempts 7 ==>
     word_ushr (word_shl (word_sub (word_shl (word n:int32) 3) (word n)) 16) 16 = word(7*n)`;;

let MLDSA_SIGN87_NONCE_WORD = assume_spec MLDSA_SIGN87_NONCE_WORD_STMT;;

let mldsa_sign_larger_nonce name l reg head target out seed lemma =
  let at = vsubst[mk_small_numeral l,`l:num`;reg,`counter:(riscvstate,int32)component`;
       mk_small_numeral head,`head:num`;mk_small_numeral (head+44),`call:num`;
       mk_small_numeral (head+48),`ret:num`;mk_small_numeral target,`target:num`;
       mk_small_numeral out,`out:num`;mk_small_numeral seed,`seed:num`] in
  let exec = MLDSA_SIGNING_EXEC name (head,head+48) in
  prove(at `!n pc e sp. aligned 4 (word pc:int32) /\ n < mld_max_signing_attempts l
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+head) /\ read SP s = sp /\ read (counter:(riscvstate,int32)component) s = word n /\ read events s = e)
      (\s. read PC s = word(pc+target) /\ read RA s = word(pc+ret) /\
           C_ARGUMENTS [word_add sp (word out);word_add sp (word seed);word(l*n)] s /\
           read events s = CONS(EventJump(word(pc+call),word(pc+target),T)) e)
      (MAYCHANGE [PC;RA;A0;A1;A2] ,, MAYCHANGE [events])`,
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--11) THEN
    RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) 12 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[C_ARGUMENTS;lemma]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_NONCE_CALL  = assuming_proofs (fun () ->
  mldsa_sign_larger_nonce "signature_65_nonce" 5 `S3` 0xe9e4
    (layout "mldsa65_polyvecl_uniform_gamma1") 0xf420 0xbce0 MLDSA_SIGN65_NONCE_WORD);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_NONCE_CALL  = assuming_proofs (fun () ->
  mldsa_sign_larger_nonce "signature_87_nonce" 7 `S11` 0x13308
    (layout "mldsa87_polyvecl_uniform_gamma1") 0x18520 0x13ce0 MLDSA_SIGN87_NONCE_WORD);;

(* ML-DSA-65 loads 13105 from sp+24. ML-DSA-87 compares bits 15:4
   of the old index with 585, i.e. the old index with 9360. Both
   advance the index before the comparison, on rejection only. *)
let mldsa_sign_retry_test l shift cutoff =
  let inst = vsubst[mk_small_numeral l,`l:num`;mk_small_numeral shift,`k:num`;
                    mk_small_numeral cutoff,`c:num`] in
  prove(inst `!n. n < mld_max_signing_attempts l ==>
        (word_ult (word_ushr (word_shl (word n:int32) 16) k) (word c) <=>
         n+1 < mld_max_signing_attempts l)`,
    REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES;WORD_ULT;VAL_WORD_USHR;WORD_SHL_WORD;
                VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `n<13106 ==> 65536*n<4294967296`;
      ARITH_RULE `n<9361 ==> 65536*n<4294967296`] THEN ARITH_TAC);;

let MLDSA_SIGN65_RETRY_TEST  = assuming_proofs (fun () ->
  mldsa_sign_retry_test 5 16 13105);;

let MLDSA_SIGN87_RETRY_TEST  = assuming_proofs (fun () ->
  mldsa_sign_retry_test 7 20 585);;

let mldsa_sign_larger_decision name l head entry index status before load test =
  let at = vsubst[mk_small_numeral l,`l:num`;mk_small_numeral head,`head:num`;
     mk_small_numeral entry,`entry:num`;index,`idx:(riscvstate,int32)component`;
     status,`st:(riscvstate,int32)component`;before,`before:int32->riscvstate->bool`;
     load,`load:int32->(32 address_uarch_event)list`] in
  let norm tm = rhs(concl(DEPTH_CONV NUM_ADD_CONV (rhs(concl(DEPTH_CONV BETA_CONV (at tm)))))) in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+40) in
  let result = MATCH_MP (SPEC `n:num` test) (ASSUME(at `n < mld_max_signing_attempts l`)) in
  prove(norm `!pc n bad e sp. n < mld_max_signing_attempts l /\ aligned 16 sp
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+entry) /\ read SP s = sp /\ before sp s /\ read idx s = word n /\
          read st s = (if bad then word 0xffffffff else word 0) /\ read events s = e)
     (\s. let again = n+1 < mld_max_signing_attempts l in
          read idx s = (if bad then word(n+1) else word n) /\
          (if bad then
             (if again then read PC s = word(pc+head) /\ read st s = word 0xffffffff
              else read PC s = word(pc+(entry+40)) /\ read st s = word 0xfffffffc)
           else read PC s = word(pc+(entry+64)) /\ read st s = word 0) /\
          read events s = APPEND
           (if bad then APPEND
               (if again then [EventJump(word(pc+(entry+24)),word(pc+head),T)]
                else [EventJump(word(pc+(entry+32)),word(pc+(entry+40)),T);
                      EventJump(word(pc+(entry+24)),word(pc+(entry+28)),F)])
               (APPEND (load sp) [EventJump(word(pc+(entry+4)),word(pc+(entry+8)),F)])
            else [EventJump(word(pc+(entry+36)),word(pc+(entry+64)),T);
                  EventJump(word(pc+(entry+4)),word(pc+(entry+36)),T)]) e)
     (MAYCHANGE [PC;A0;A1;idx;st] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ASM_CASES_TAC `bad:bool` THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC (at `n+1 < mld_max_signing_attempts l`) THEN ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--6) THEN
      RV32_IMAGE_STEPS_TAC exec [7] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[result;REWRITE_RULE[WORD_ULT] result;
          CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV) (REWRITE_RULE[WORD_ULT] result)]) THEN
      FIRST_ASSUM(fun th -> if concl th = at `n+1 < mld_max_signing_attempts l` ||
                               concl th = at `~(n+1 < mld_max_signing_attempts l)`
                 then RULE_ASSUM_TAC(REWRITE_RULE[th]) else failwith "attempt index") THENL
       [ALL_TAC;RV32_IMAGE_STEPS_TAC exec [8;9]];
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1;2;3]] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;WORD_ADD]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION  = assuming_proofs (fun () ->
  mldsa_sign_larger_decision "signature_65_decision" 5 0xe9e4 0xef4c `S3` `S7`
    `\sp s. read(memory :> bytes32(word_add sp (word 24))) s = word 13105`
    `\sp:int32. [EventLoad(word_add sp (word 24),4)]` MLDSA_SIGN65_RETRY_TEST);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION  = assuming_proofs (fun () ->
  mldsa_sign_larger_decision "signature_87_decision" 7 0x13308 0x13870 `S11` `S6`
    `\(sp:int32) (s:riscvstate). T` `\sp:int32. []:(32 address_uarch_event)list` MLDSA_SIGN87_RETRY_TEST);;
