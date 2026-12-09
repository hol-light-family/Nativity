(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_SIGN44_ENTER_EXEC =
  MLDSA_SIGNING_EXEC "signature_44_unpack_call" (layout "mldsa44_signature_internal",0xa068);;

(* The first call exposes the real (rho,tr,key,t0,s1,s2,sk) output order.
   work is down-aligned after subtracting 0x7f0 and then 0xa490. *)
let mldsa_signing_unpack_call exec entry target local_size rho k saved_mu =
  let n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(entry+192),`callpc:num`;n(entry+196),`nextpc:num`;n target,`target:num`;
    n local_size,`local_size:num`;n rho,`rhooff:num`;n(rho+32),`troff:num`;n(rho+96),`keyoff:num`;
    n(rho+128),`muoff:num`;n(32+1024*k),`t0off:num`;n(32+2048*k),`s1off:num`;
    saved_mu,`saved_mu:(riscvstate,int32)component`] in
  prove (at `!pc restore work sig m mlen pre prelen coins sk ext saved ra e.
    aligned 4 (word pc:int32) /\ aligned 16 restore /\
    word_and (word_sub restore (word local_size)) (word 4294967264) = work /\
    nonoverlapping (word_add restore (word 1980),52) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+entry) /\ read SP s = word_add restore (word 2032) /\
          C_ARGUMENTS [sig;m;mlen;pre;prelen;coins;sk;ext] s /\
            read RA s = ra /\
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
            read S11 s = saved 11 /\ read events s = e)
     (\s. read PC s = word(pc+target) /\ read RA s = word(pc+nextpc) /\
          read SP s = work /\ read S0 s = word_add restore (word 2032) /\
          read S1 s = sig /\ read S6 s = m /\ read S7 s = mlen /\ read S9 s = pre /\
          read S8 s = prelen /\ read S4 s = coins /\ read S11 s = ext /\
          read saved_mu s = word_add work (word muoff) /\ read S10 s = word_add work (word troff) /\
          read S5 s = word_add work (word keyoff) /\
          C_ARGUMENTS [word_add work (word rhooff); word_add work (word troff);
                       word_add work (word keyoff); word_add work (word t0off);
                       word_add work (word s1off); word_add work (word 0x20); sk] s /\
            read (memory :> bytes32(word_add restore (word 2028))) s = ra /\
            read (memory :> bytes32(word_add restore (word 2024))) s = saved 0 /\
            read (memory :> bytes32(word_add restore (word 2020))) s = saved 1 /\
            read (memory :> bytes32(word_add restore (word 2016))) s = saved 2 /\
            read (memory :> bytes32(word_add restore (word 2012))) s = saved 3 /\
            read (memory :> bytes32(word_add restore (word 2008))) s = saved 4 /\
            read (memory :> bytes32(word_add restore (word 2004))) s = saved 5 /\
            read (memory :> bytes32(word_add restore (word 2000))) s = saved 6 /\
            read (memory :> bytes32(word_add restore (word 1996))) s = saved 7 /\
            read (memory :> bytes32(word_add restore (word 1992))) s = saved 8 /\
            read (memory :> bytes32(word_add restore (word 1988))) s = saved 9 /\
            read (memory :> bytes32(word_add restore (word 1984))) s = saved 10 /\
            read (memory :> bytes32(word_add restore (word 1980))) s = saved 11 /\
          read events s = APPEND
              [EventJump(word(pc+callpc),word(pc+target),T);
                     EventStore(word_add restore (word 1980),4);
                     EventStore(word_add restore (word 1984),4);
                     EventStore(word_add restore (word 1988),4);
                     EventStore(word_add restore (word 1992),4);
                     EventStore(word_add restore (word 1996),4);
                     EventStore(word_add restore (word 2000),4);
                     EventStore(word_add restore (word 2004),4);
                     EventStore(word_add restore (word 2008),4);
                     EventStore(word_add restore (word 2012),4);
                     EventStore(word_add restore (word 2016),4);
                     EventStore(word_add restore (word 2020),4);
                     EventStore(word_add restore (word 2024),4);
                     EventStore(word_add restore (word 2028),4)] e)
     (MAYCHANGE [PC;RA;SP;T0;A0;A1;A2;A3;A4;A5;S0;S1;saved_mu;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add restore (word 1980),52)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec (1--48) THEN
  RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) 49 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_UNPACK_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_call MLDSA_SIGN44_ENTER_EXEC (layout "mldsa44_signature_internal")
    (layout "mldsa44_unpack_sk") 0xa490 0x7020 4 `S3`);;
