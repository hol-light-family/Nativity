(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/calls.ml";;

needs "riscv/proofs/consttime.ml";;

(* The first SHAKE256 call absorbs the 32-byte seed followed by k and l.
   The eight word stores and halfword store need only aligned output.
   The seed itself is read one byte at a time. *)
let MLDSA_RV32_KEYPAIR_SEED_RULE level k l first call off saved live =
  let num = mk_small_numeral in
  let addr p i = if i=0 then p else
    vsubst[p,`p:int32`;num i,`i:num`] `word_add p (word i):int32` in
  let inst = vsubst[num (k+256*l),`domain:num`;num first,`first:num`;num call,`call:num`;
                    num(call+4),`next:num`] in
  let src = `coins:int32` and sp = `sp:int32` in
  let dst = addr sp off and out = addr sp (off+64) in
  let loads = map (fun i -> vsubst[addr src i,`p:int32`] `EventLoad(p:int32,1)`)
                  ((0--27)@[29;28;30;31]) in
  let stores = map (fun i -> vsubst[addr sp (off+4*i),`p:int32`] `EventStore(p:int32,4)`) (0--7) in
  let events = mk_list(inst `EventJump(word(pc+call),word(pc + mldsa_shake256):int32,T)` ::
    vsubst[addr sp (off+32),`p:int32`] `EventStore(p:int32,2)` :: rev stores @ rev loads,
    `:32 address_uarch_event`) in
  let live = if live = [] then `T` else list_mk_conj(map (fun (r,n) -> vsubst[r,`r:(riscvstate,int32)component`;
                          addr sp n,`a:int32`] `read r (s:riscvstate) = a:int32`) live) in
  let regs = mk_list([`PC`;`RA`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`;
                      `T0`;`T1`;`T2`;`T3`;`T4`;`T5`;`T6`] @ saved,
                     `:(riscvstate,int32)component`) in
  let stmt = inst (subst [regs,`regs:((riscvstate,int32)component)list`;dst,`dst:int32`;out,`out:int32`;addr sp (off+32),`tag:int32`;
    events,`es:(32 address_uarch_event)list`]
    `aligned 4 sp /\ aligned 4 (word pc:int32) /\ nonoverlapping (dst,34) (word pc,libmldsa_size)
      ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+first) /\ read SP s = sp /\ read A2 s = coins /\
            read (memory :> bytes256 coins) s = m /\ read events s = e)
       (\s. read PC s = word(pc + mldsa_shake256) /\ read RA s = word(pc+next) /\
            C_ARGUMENTS [out;word 128;dst;word 34] s /\ LIVE s /\
            read (memory :> bytes256 dst) s = m /\ read (memory :> bytes16 tag) s = word domain /\
            read events s = APPEND es e /\ memaccess_inbounds es [coins,32] [dst,34])
       (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(dst,34)])`) in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;sp;src;`m:int256`;`pc:num`],
    vsubst[mk_abs(`s:riscvstate`,live),`LIVE:riscvstate->bool`] stmt) in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_keypair_seed_copy") (first,call+4) in
  let n = (call-first)/4 in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE (READ_MEMORY_SPLIT_CONV 5) o
      check (fun th -> concl th = `read(memory :> bytes256 coins) s0 = m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA44_KEYPAIR_INTERNAL_SHAKE256_CALL  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_SEED_RULE 44 4 4 0x97c8 0x9978 0x1060
    [`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`] [`S9`,0x10a0; `S10`,0x1060]);;

let MLDSA65_KEYPAIR_INTERNAL_SHAKE256_CALL  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_SEED_RULE 65 6 5 0xe0fc 0xe294 0x1460
    [`S3`;`S4`;`S5`;`S6`;`S7`;`S8`] []);;

let MLDSA87_KEYPAIR_INTERNAL_SHAKE256_CALL  = assuming_proofs (fun () ->
  MLDSA_RV32_KEYPAIR_SEED_RULE 87 8 7 0x129b8 0x12b50 0x1c60
    [`S2`;`S3`;`S4`;`S5`;`S6`;`S7`] []);;
