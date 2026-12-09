(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_pk_from_sk_enter entry lower =
  let n=mk_small_numeral and s=`s:riscvstate` in
  let at=vsubst[n entry,`entry:num`;n(entry+68),`stop:num`;n lower,`lower:num`] in
  let exec=MLDSA_SIGNING_EXEC ("pk_from_sk_enter_"^string_of_int entry) (entry,entry+68) in
  let js=0--7 in
  let saved j=mk_comb(`saved:num->int32`,n j) in
  let before=map(fun j->mk_eq(list_mk_icomb "read" [mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`);s],saved j))js in
  let after=map(fun j->vsubst[n(2024-4*j),`off:num`;saved j,`x:int32`] `read(memory :> bytes32(word_add restore (word off))) s=x`)js in
  let events=map(fun j->vsubst[n(1996+4*j),`off:num`] `EventStore(word_add restore (word off):int32,4)`)(0--8) in
  let stmt=vsubst[mk_abs(s,list_mk_conj before),`initial:riscvstate->bool`;mk_abs(s,list_mk_conj after),`spilled:riscvstate->bool`;
    mk_list(events,`:32 address_uarch_event`),`delta:(32 address_uarch_event)list`]
    (at `aligned 4 (word pc:int32) /\ aligned 4 restore /\
      word_and (word_sub restore (word lower)) (word 4294967264)=work /\
      nonoverlapping (word_add restore (word 1996),36) (word pc,libmldsa_size) ==>
      ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s=word(pc+entry) /\ read SP s=word_add restore (word 2032) /\ read RA s=ra /\
            C_ARGUMENTS [pk;sk] s /\ initial s /\ read events s=e)
       (\s. read PC s=word(pc+stop) /\ read SP s=work /\ read S0 s=word_add restore (word 2032) /\
            read S1 s=pk /\ read S2 s=sk /\ read A1 s=sk /\ spilled s /\
            read(memory :> bytes32(word_add restore (word 2028))) s=ra /\ read events s=APPEND delta e)
       (MAYCHANGE [PC;SP;S0;S1;S2;A2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add restore (word 1996),36)])`) in
  let goal=list_mk_forall([`e:(32 address_uarch_event)list`;`pc:num`;`restore:int32`;`work:int32`;
    `pk:int32`;`sk:int32`;`ra:int32`;`saved:num->int32`],stmt) in
  prove(goal,REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--17) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[]);;
