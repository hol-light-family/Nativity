(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* At unpack_sk's return, ext selects whether m already contains the
   64-byte representative. Otherwise mld_H44 receives tr, prefix and
   message in that order. *)
let mldsa_signing_mu_call name entry hashpc compact =
  let n=mk_small_numeral in
  let finish=entry+(if compact then 56 else 68) in
  let args=if compact then `\dst tr pre prelen m mlen. [dst:int32;tr;word 64;pre;prelen;m;mlen]`
           else `\dst tr pre prelen m mlen. [dst:int32;word 64;tr;word 64;pre;prelen;m;mlen]` in
  let at=vsubst[n entry,`entry:num`;n hashpc,`hashpc:num`;n finish,`finish:num`;n(finish-4),`hashcall:num`;
    n(entry+24),`copyret:num`;n(entry+20),`copycall:num`;n(entry+28),`hashstart:num`;
    n(entry+(if compact then 8 else 0)),`branch:num`;n(entry+(if compact then 12 else 4)),`copystart:num`;
    (if compact then `S2` else `S3`),`mureg:(riscvstate,int32)component`] in
  let specialize tm=rhs(concl(DEPTH_CONV BETA_CONV (at (vsubst[args,mk_var("hashargs",type_of args)] tm)))) in
  prove (specialize `!pc ext dst tr pre prelen m mlen e. aligned 4 (word pc:int32)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+entry) /\ read S11 s = ext /\ read mureg s = dst /\
          read S10 s = tr /\ read S9 s = pre /\ read S8 s = prelen /\
          read S6 s = m /\ read S7 s = mlen /\ read events s = e)
     (\s. if ext = word 0 then
           read PC s = word(pc+hashpc) /\ read RA s = word(pc+finish) /\
           C_ARGUMENTS (hashargs dst tr pre prelen m mlen) s /\
           read events s = APPEND [EventJump(word(pc+hashcall),word(pc+hashpc),T);
                                   EventJump(word(pc+branch),word(pc+hashstart),T)] e
          else read PC s = word(pc + plt_memcpy) /\ read RA s = word(pc+copyret) /\
           C_ARGUMENTS [dst;m;word 64] s /\
           read events s = APPEND [EventJump(word(pc+copycall),word(pc + plt_memcpy),T);
                                   EventJump(word(pc+branch),word(pc+copystart),F)] e)
     (MAYCHANGE [PC;RA;A0;A1;A2;A3;A4;A5;A6;A7] ,, MAYCHANGE [events])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,finish) in
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `ext:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--(if compact then 3 else 1)) THENL
   [RV32_IMAGE_STEPS_TAC exec ((if compact then 4 else 2)--(if compact then 9 else 10)) THEN
    RV32_JALR_STEP_TAC exec (at `word(pc+hashpc):int32`) (if compact then 10 else 11);
    RV32_IMAGE_STEPS_TAC exec ((if compact then 4 else 2)--5) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 6] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS;APPEND]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU_CALL  = assuming_proofs (fun () ->
  mldsa_signing_mu_call "signature_mu_select" 0xa068 (layout "mld_H44") false);;
