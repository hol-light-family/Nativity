(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keypair_random_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_common.ml";;

let rv32_keypair_random_events = new_definition
 `rv32_keypair_random_events entry callee body cleanup pre pksize re de ce he me
                             (pk:int32) (sk:int32) pc stackpointer ra failed (rho:num) =
   let sp = word_sub stackpointer (word 96):int32 in
   let buf = word_and sp (word 4294967264) in
   let ip = \ofs. word(pc + (entry + ofs)):int32 in
   let before = APPEND (re pc buf (word 64:int32) (ip 56))
       [EventJump(ip 52,word(pc+plt_randombytes),T);
        EventStore(word_add sp (word 76),4); EventStore(word_add sp (word 80),4);
        EventStore(word_add sp (word 84),4); EventStore(word_add sp (word 88),4);
        EventStore(word_add sp (word 92),4)] in
   let after = if failed then
       APPEND [EventJump(ip 64,ip cleanup,T); EventJump(ip 56,ip 60,F)] before
     else
       let called = APPEND (de pk sk buf pc buf (ip 88) rho)
         (APPEND [EventJump(ip 84,word(pc+callee),T); EventJump(ip 56,ip 68,T)] before) in
       let copied = APPEND (ce pc (word_add sk (word pre)) pk (word pksize:int32) (ip(body+20)))
         (APPEND [EventJump(ip(body+16),word(pc+plt_memcpy),T); EventJump(ip 88,ip body,T)] called) in
       let hashed = APPEND (he pk (word_add sk (word(pre+pksize))) pksize pc
                              (word_sub buf (word 544)) (ip(cleanup-24)))
         (CONS (EventJump(ip(cleanup-28),word(pc+mlkem_sha3_256),T)) copied) in
       APPEND (ce pc (word_add sk (word(pre+pksize+32))) (word_add buf (word 32))
                 (word 32) (ip(cleanup-4)))
         (CONS (EventJump(ip(cleanup-8),word(pc+plt_memcpy),T)) hashed) in
   APPEND [EventJump(ip(cleanup+56),ra,T);
           EventLoad(word_add sp (word 76),4); EventLoad(word_add sp (word 80),4);
           EventLoad(word_add sp (word 84),4); EventLoad(word_add sp (word 88),4);
           EventLoad(word_add sp (word 92),4)]
     (APPEND (me pc buf (word 0:int32) (word 64:int32) (ip(cleanup+24)))
       (CONS (EventJump(ip(cleanup+20),word(pc+plt_memset),T)) after))`;;

let RV32_KEYPAIR_ENTER_TAC functional safe k subst exec =
  (if functional then RV32_KEYPAIR_FUNCTIONAL_IMPORTS_TAC
    ["rng",MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_CORRECT;
     "wipe",MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT] else
  RV32_KEYPAIR_CONTRACTS_TAC ~safe
    ["re","rng",MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_SUBROUTINE_SAFE;
     "me","wipe",MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL] THEN
  EXISTS_TAC (vsubst subst
    `rv32_keypair_random_events entry callee body cleanup pre pksize re de ce he me`)) THEN
  MAP_EVERY X_GEN_TAC ((if functional then [] else [`e:(32 address_uarch_event)list`]) @ [`pk:int32`; `sk:int32`; `pc:num`]) THEN
  WORD_FORALL_OFFSET_TAC 96 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`; `buf:int32`] THEN
  RV32_RANDOM_INTRO_TAC 96 THEN
  (if k=3 then ALL_TAC else RV32_RANDOM_ZERO_TAC 96 `MAX depth 544`) THEN
  RV32_IMAGE_STEPS_TAC exec (1--13) THEN
  RV32_JALR_STEP_TAC exec `word(pc+plt_randombytes):int32` 14 THEN
  RV32_RANDOM_CALL_TAC exec "rng" (rv32_keypair_call_args functional [`pc:num`; `read A0 s`; `read A1 s`; `read RA s`]) 15;;

let RV32_KEYPAIR_WIPE_TAC functional exec n =
  RV32_IMAGE_STEPS_TAC exec (n--(n+4)) THEN
  RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` (n+5) THEN
  RV32_KEYPAIR_GOT_TAC MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET (n+5) THEN
  RV32_RANDOM_CALL_TAC exec "wipe"
    (rv32_keypair_call_args functional [`pc:num`; `read A0 s`; `read A1 s`; `read A2 s`; `read RA s`]) (n+6) THEN
  RV32_IMAGE_STEPS_TAC exec ((n+7)--(n+15)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let RV32_KEYPAIR_TRACE_TAC =
  REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
    rv32_keypair_random_events; LET_DEF; LET_END_DEF;
    WORD_RULE `word_sub (word_add sp (word 96)) (word 96):int32 = sp`;
    GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_KEYPAIR_SIZES variant k =
  let symbol = "mlkem"^string_of_int variant in
  let n x t = mk_small_numeral x,t in
  [parse_term symbol,`params:num#num#num#num#num`; n k `k:num`;
   n (layout(symbol^"_keypair")) `entry:num`;
   n (layout(symbol^"_indcpa_keypair_derand")) `callee:num`;
   n (if k=2 then 140 else 144) `body:num`; n (if k=2 then 204 else 212) `cleanup:num`;
   n (384*k) `pre:num`; n (384*k+32) `pksize:num`];;

let RV32_KEYPAIR_INDCPA_TAC functional exec subst =
  RV32_IMAGE_STEPS_TAC exec (16--20) THEN
  RV32_JALR_STEP_TAC exec (vsubst subst `word(pc+callee):int32`) 21 THEN
  MAP_EVERY (fun (name,addr) ->
    X_CHOOSE_THEN (mk_var(name,`:byte list`)) STRIP_ASSUME_TAC
      (SPECL [`s21:riscvstate`; addr; `32`] RV32_RANDOM_BYTES))
    ["d",`buf:int32`; "z",`word_add buf (word 32):int32`] THEN
  FIRST_ASSUM (fun th -> let th' = SPEC `d:byte list` th in
    if not (is_imp(concl th') && lhand(concl th') = `LENGTH(d:byte list) = 32`)
    then failwith "sampler premise" else
    FIRST_ASSUM(ASSUME_TAC o MP th')) THEN
  RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s21:riscvstate` THEN
  RV32_RANDOM_CALL_TAC exec "indcpa"
    (rv32_keypair_call_args functional [`pk:int32`; `sk:int32`; `buf:int32`; `d:byte list`;
     `pc:num`; `buf:int32`; `read RA s`]) 22;;

let MLKEM_RANDOM_KEYPAIR_RULE ?(functional=false) ?(safe=false) variant k params stmt =
  let subst = RV32_KEYPAIR_SIZES variant k in
  let lengths = RV32_KEYPAIR_LENGTHS subst params and n = if k=2 then 42 else 43 in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int variant^"_keypair") in
  prove(stmt,
    RV32_KEYPAIR_ENTER_TAC functional safe k subst exec THEN ASM_CASES_TAC `read A0 s15 = word 0` THENL
     [RV32_KEYPAIR_INDCPA_TAC functional exec subst THEN RV32_IMAGE_STEPS_TAC exec [23] THEN
      RV32_KEYPAIR_PACK_TAC ~functional ~safe exec k subst lengths `buf:int32` 24 THEN
      RV32_IMAGE_STEPS_TAC exec [n] THEN RV32_KEYPAIR_WIPE_TAC functional exec (n+1) THEN
      (let success = DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`d:byte list`; `z:byte list`] THEN
         RV32_KEYPAIR_SERIALIZE_TAC k params lengths in
       let trace = REWRITE_TAC[WORD_REDUCE_CONV `(word 0:int32) = word 4294967293`] THEN RV32_KEYPAIR_TRACE_TAC in
       if functional then success else if safe then trace else CONJ_TAC THENL [success;trace]);
      RV32_IMAGE_STEPS_TAC exec (16--18) THEN RV32_KEYPAIR_WIPE_TAC functional exec 19 THEN
      (if functional then ALL_TAC else RV32_KEYPAIR_TRACE_TAC)]);;
