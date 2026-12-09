(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* Clang builds the SHA3-512 input d || byte(k) with 32 byte loads,
   eight word stores and one byte store. Registers S1/S2 hold the two
   output pointers on entry. Also record the callee-saved registers
   used after SHA3 returns. *)

let RV32_INDCPA_SEED_RULE k first call off live =
  let num = mk_small_numeral in
  let addr p i = if i=0 then p else
    vsubst[p,`p:int32`;num i,`i:num`] `word_add p (word i):int32` in
  let inst = vsubst[num k,`k:num`;num first,`first:num`;num call,`call:num`;
                    num(call+4),`next:num`] in
  let src = `coins:int32` and sp = `sp:int32` in
  let dst = addr sp off and out = addr sp (off+64) in
  let loads = map (fun i -> vsubst[addr src i,`p:int32`] `EventLoad(p:int32,1)`)
                  ((0--27)@[29;28;30;31]) in
  let stores = map (fun i -> vsubst[addr sp (off+4*i),`p:int32`] `EventStore(p:int32,4)`) (0--7) in
  let events = mk_list(inst `EventJump(word(pc+call),word(pc+mlkem_sha3_512):int32,T)` ::
    vsubst[addr sp (off+32),`p:int32`] `EventStore(p:int32,1)` :: rev stores @ rev loads,
    `:32 address_uarch_event`) in
  let live = list_mk_conj(map (fun (r,n) -> vsubst[r,`r:(riscvstate,int32)component`;
                          addr sp n,`a:int32`] `read r (s:riscvstate) = a:int32`) live) in
  let stmt = inst (subst [dst,`dst:int32`;out,`out:int32`;addr sp (off+32),`tag:int32`;
    events,`es:(32 address_uarch_event)list`]
    `aligned 4 sp /\ aligned 4 (word pc:int32) /\ nonoverlapping (dst,33) (word pc,libmlkem_size)
      ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+first) /\ read SP s = sp /\ read A2 s = coins /\
            read (memory :> bytes256 coins) s = m /\ read events s = e)
       (\s. read PC s = word(pc+mlkem_sha3_512) /\ read RA s = word(pc+next) /\
            C_ARGUMENTS [out;dst;word 33] s /\ LIVE s /\
            read (memory :> bytes256 dst) s = m /\ read (memory :> bytes8 tag) s = word k /\
            read events s = APPEND es e /\ memaccess_inbounds es [coins,32] [dst,33])
       (MAYCHANGE [PC; RA; A0; A1; A2; A3; A4; A5; A6; A7; T0; T1; T2; T3; T4; T5; T6;
                   S3; S4; S5; S6; S7; S8] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(dst,33)])`) in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;sp;src;`m:int256`;`pc:num`],
    vsubst[mk_abs(`s:riscvstate`,live),`LIVE:riscvstate->bool`] stmt) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int (k*256)^"_indcpa_keypair_derand") in
  let n = (call-first)/4 in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE (READ_MEMORY_SPLIT_CONV 5) o
      check (fun th -> concl th = `read(memory :> bytes256 coins) s0 = m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_512):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLKEM512_INDCPA_KEYPAIR_SHA3_512_CALL = assuming_proofs (fun () -> RV32_INDCPA_SEED_RULE 2 0x86cc 0x888c 0x1620
  [`S3`,0x1680; `S4`,0x1620; `S5`,0x1660; `S6`,0x1620; `S8`,0xa3c]);;

let MLKEM768_INDCPA_KEYPAIR_SHA3_512_CALL = assuming_proofs (fun () -> RV32_INDCPA_SEED_RULE 3 0xbb60 0xbd18 0x2720
  [`S3`,0x2780; `S4`,0x2760; `S5`,0x2720]);;

let MLKEM1024_INDCPA_KEYPAIR_SHA3_512_CALL = assuming_proofs (fun () -> RV32_INDCPA_SEED_RULE 4 0x2fec 0x318c 0x3c20
  [`S3`,0x3c20; `S6`,0x143c]);;
